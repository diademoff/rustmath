package org.rustmath.ui.math

import androidx.compose.foundation.Canvas
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.defaultMinSize
import androidx.compose.foundation.layout.fillMaxHeight
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.width
import androidx.compose.material3.MaterialTheme
import androidx.compose.runtime.Composable
import androidx.compose.runtime.remember
import androidx.compose.ui.Modifier
import androidx.compose.ui.draw.drawBehind
import androidx.compose.ui.geometry.CornerRadius
import androidx.compose.ui.geometry.Rect
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.graphics.Path
import androidx.compose.ui.graphics.PathEffect
import androidx.compose.ui.graphics.StrokeCap
import androidx.compose.ui.graphics.drawscope.Stroke
import androidx.compose.ui.layout.Layout
import androidx.compose.ui.layout.Measurable
import androidx.compose.ui.layout.MeasurePolicy
import androidx.compose.ui.layout.Placeable
import androidx.compose.ui.layout.layoutId
import androidx.compose.ui.platform.LocalDensity
import androidx.compose.ui.unit.Constraints
import androidx.compose.ui.unit.TextUnit
import androidx.compose.ui.unit.dp
import org.rustmath.editor.analysis.ParenPair
import org.rustmath.editor.analysis.RowAnalysis
import org.rustmath.editor.model.MathNode
import org.rustmath.editor.model.RowNode
import org.rustmath.editor.model.isLParen
import org.rustmath.editor.model.isRParen
import kotlin.math.roundToInt

private const val SUP_RAISE_FRACTION = 0.42f
private const val SUB_DROP_FRACTION = 0.55f

internal sealed interface RowLayoutTag {
    data class Real(val index: Int) : RowLayoutTag
    data class GhostOpen(val pairIndex: Int) : RowLayoutTag
    data class GhostClose(val pairIndex: Int) : RowLayoutTag
    data class MissingBase(val nodeIndex: Int) : RowLayoutTag
}

/**
 * Three-pass mathematical row layout:
 * 1. Measures all non-paren regular children and missing-base placeholders.
 * 2. Auto-sizes matched and ghost parentheses inside-out from measured content heights.
 * 3. Vertically raises `Sup` and lowers `Sub` against their preceding atom's measured bounds.
 *
 * Each Compose [Measurable] is measured strictly once per layout pass, and only real children
 * are published into [RowLayoutGeometry.childRects] (ghost parens never enter `CaretMap`).
 */
@Composable
internal fun FormulaThreePassRowLayout(
    row: RowNode,
    analysis: RowAnalysis,
    fontSize: TextUnit,
    onGeometryLaidOut: ((RowLayoutGeometry) -> Unit)?,
    modifier: Modifier = Modifier,
    content: @Composable () -> Unit,
) {
    val density = LocalDensity.current
    val minParenHeightPx = with(density) { (fontSize.value * 1.18f).coerceAtLeast(16f).dp.roundToPx() }
    val parenVPadPx = with(density) { 2.dp.roundToPx() }
    val missingGapPx = with(density) { 2.dp.roundToPx() }

    val policy = remember(row, analysis, minParenHeightPx, parenVPadPx, missingGapPx, onGeometryLaidOut) {
        buildThreePassMeasurePolicy(row, analysis, minParenHeightPx, parenVPadPx, missingGapPx, onGeometryLaidOut)
    }
    Layout(content = content, modifier = modifier, measurePolicy = policy)
}

private fun buildThreePassMeasurePolicy(
    row: RowNode,
    analysis: RowAnalysis,
    minParenHeightPx: Int,
    parenVPadPx: Int,
    missingGapPx: Int,
    onGeometryLaidOut: ((RowLayoutGeometry) -> Unit)?,
): MeasurePolicy = MeasurePolicy { measurables, constraints ->
    val n = row.size
    if (n == 0) {
        onGeometryLaidOut?.invoke(RowLayoutGeometry(emptyList(), 0f))
        return@MeasurePolicy layout(0, 0, alignmentLines = mapOf(MathAxis to 0)) {}
    }

    val loose = constraints.copy(minWidth = 0, minHeight = 0)
    val realM = arrayOfNulls<Measurable>(n)
    val ghostOpenM = linkedMapOf<Int, Measurable>()
    val ghostCloseM = linkedMapOf<Int, Measurable>()
    val missingBaseM = linkedMapOf<Int, Measurable>()

    for (m in measurables) {
        when (val tag = m.layoutId) {
            is RowLayoutTag.Real -> if (tag.index in 0 until n) realM[tag.index] = m
            is RowLayoutTag.GhostOpen -> ghostOpenM[tag.pairIndex] = m
            is RowLayoutTag.GhostClose -> ghostCloseM[tag.pairIndex] = m
            is RowLayoutTag.MissingBase -> missingBaseM[tag.nodeIndex] = m
        }
    }

    // Pass 1: Measure all regular non-paren children and missing-base placeholders.
    val realP = arrayOfNulls<Placeable>(n)
    val realAxis = IntArray(n)
    val missingP = linkedMapOf<Int, Placeable>()
    for (i in 0 until n) {
        val child = row.children[i]
        if (child.isLParen() || child.isRParen()) continue
        val p = realM[i]?.measure(loose) ?: continue
        realP[i] = p
        realAxis[i] = p.mathAxisOrCenter()
    }
    for ((idx, m) in missingBaseM) {
        missingP[idx] = m.measure(loose)
    }

    // Pass 2: Auto-size matched and ghost parentheses inside-out.
    val ghostOpenP = linkedMapOf<Int, Placeable>()
    val ghostOpenAxis = linkedMapOf<Int, Int>()
    val ghostCloseP = linkedMapOf<Int, Placeable>()
    val ghostCloseAxis = linkedMapOf<Int, Int>()

    for ((pairIdx, pair) in analysis.parenPairs.withIndex()) {
        val (above, below) = measureParenSpanExtents(pair, row, realP, realAxis, missingP, minParenHeightPx)
        val parenH = (above + below + parenVPadPx).coerceAtLeast(minParenHeightPx)
        val pAxis = if (pair.isEmptyGroup) parenH / 2 else above + parenVPadPx / 2
        val parenC = Constraints(minWidth = 0, maxWidth = constraints.maxWidth, minHeight = parenH, maxHeight = parenH)

        if (pair.openIdx in 0 until n && realP[pair.openIdx] == null) {
            realP[pair.openIdx] = realM[pair.openIdx]?.measure(parenC)
            realAxis[pair.openIdx] = pAxis
        }
        if (pair.closeIdx in 0 until n && realP[pair.closeIdx] == null) {
            realP[pair.closeIdx] = realM[pair.closeIdx]?.measure(parenC)
            realAxis[pair.closeIdx] = pAxis
        }
        if (pair.hasGhostOpen) {
            ghostOpenM[pairIdx]?.measure(parenC)?.let { p ->
                ghostOpenP[pairIdx] = p
                ghostOpenAxis[pairIdx] = pAxis
            }
        }
        if (pair.hasGhostClose) {
            ghostCloseM[pairIdx]?.measure(parenC)?.let { p ->
                ghostCloseP[pairIdx] = p
                ghostCloseAxis[pairIdx] = pAxis
            }
        }
    }
    for (i in 0 until n) {
        if (realP[i] == null) {
            val fallbackC = Constraints(minWidth = 0, maxWidth = constraints.maxWidth, minHeight = minParenHeightPx, maxHeight = minParenHeightPx)
            realP[i] = realM[i]?.measure(fallbackC)
            realAxis[i] = minParenHeightPx / 2
        }
    }

    // Pass 3: Position `Sup` and `Sub` vertically relative to their bound atom's measured height.
    val topRelAxis = IntArray(n) { i -> -realAxis[i] }
    for (i in 0 until n) {
        val child = row.children[i]
        val p = realP[i] ?: continue
        when (child) {
            is MathNode.Sup -> {
                val (refTop, _) = referenceAtomVerticalSpan(i, analysis, topRelAxis, realP, missingP, minParenHeightPx)
                topRelAxis[i] = refTop - (p.height * SUP_RAISE_FRACTION).roundToInt()
            }

            is MathNode.Sub -> {
                val (refTop, refH) = referenceAtomVerticalSpan(i, analysis, topRelAxis, realP, missingP, minParenHeightPx)
                topRelAxis[i] = (refTop + refH) - (p.height * SUB_DROP_FRACTION).roundToInt()
            }

            else -> Unit
        }
    }

    var maxAbove = 0
    var maxBelow = 0
    for (i in 0 until n) {
        val p = realP[i] ?: continue
        maxAbove = maxOf(maxAbove, -topRelAxis[i])
        maxBelow = maxOf(maxBelow, topRelAxis[i] + p.height)
    }
    for ((_, mb) in missingP) {
        maxAbove = maxOf(maxAbove, mb.height / 2)
        maxBelow = maxOf(maxBelow, mb.height - mb.height / 2)
    }
    for ((pairIdx, gp) in ghostOpenP) {
        val a = ghostOpenAxis[pairIdx] ?: (gp.height / 2)
        maxAbove = maxOf(maxAbove, a)
        maxBelow = maxOf(maxBelow, gp.height - a)
    }
    for ((pairIdx, gp) in ghostCloseP) {
        val a = ghostCloseAxis[pairIdx] ?: (gp.height / 2)
        maxAbove = maxOf(maxAbove, a)
        maxBelow = maxOf(maxBelow, gp.height - a)
    }

    val pairIndexLookup = analysis.parenPairs.withIndex().associate { it.value to it.index }
    val totalWidth = computeRowWidth(n, realP, missingP, ghostOpenP, ghostCloseP, missingGapPx)
    val totalHeight = maxAbove + maxBelow

    layout(totalWidth, totalHeight, alignmentLines = mapOf(MathAxis to maxAbove)) {
        val childRects = ArrayList<Rect>(n)
        val missingRects = linkedMapOf<Int, Rect>()
        var x = 0

        for (i in 0..n) {
            analysis.ghostClosesAt[i]?.forEach { pair ->
                val pIdx = pairIndexLookup[pair] ?: return@forEach
                val gp = ghostCloseP[pIdx] ?: return@forEach
                val y = maxAbove - (ghostCloseAxis[pIdx] ?: (gp.height / 2))
                gp.placeRelative(x, y)
                x += gp.width
            }
            analysis.ghostOpensAt[i]?.forEach { pair ->
                val pIdx = pairIndexLookup[pair] ?: return@forEach
                val gp = ghostOpenP[pIdx] ?: return@forEach
                val y = maxAbove - (ghostOpenAxis[pIdx] ?: (gp.height / 2))
                gp.placeRelative(x, y)
                x += gp.width
            }
            if (i < n) {
                missingP[i]?.let { mb ->
                    val y = maxAbove - mb.height / 2
                    mb.placeRelative(x, y)
                    missingRects[i] = Rect(x.toFloat(), y.toFloat(), (x + mb.width).toFloat(), (y + mb.height).toFloat())
                    x += mb.width + missingGapPx
                }
                val p = realP[i]
                if (p != null) {
                    val y = maxAbove + topRelAxis[i]
                    p.placeRelative(x, y)
                    childRects.add(Rect(x.toFloat(), y.toFloat(), (x + p.width).toFloat(), (y + p.height).toFloat()))
                    x += p.width
                } else {
                    childRects.add(Rect(x.toFloat(), maxAbove.toFloat(), x.toFloat(), maxAbove.toFloat()))
                }
            }
        }
        onGeometryLaidOut?.invoke(RowLayoutGeometry(childRects, maxAbove.toFloat(), missingRects))
    }
}

private fun measureParenSpanExtents(
    pair: ParenPair,
    row: RowNode,
    realP: Array<Placeable?>,
    realAxis: IntArray,
    missingP: Map<Int, Placeable>,
    minParenHeightPx: Int,
): Pair<Int, Int> {
    if (pair.isEmptyGroup) return (minParenHeightPx / 2) to (minParenHeightPx - minParenHeightPx / 2)
    var maxAbove = minParenHeightPx / 2
    var maxBelow = minParenHeightPx - minParenHeightPx / 2
    for (j in pair.contentStart until pair.contentEnd) {
        val p = realP[j] ?: continue
        val child = row.children[j]
        if (child is MathNode.Sup) {
            val prevAbove = if (j > pair.contentStart && realP[j - 1] != null) realAxis[j - 1] else maxAbove
            maxAbove = maxOf(maxAbove, prevAbove + (p.height * SUP_RAISE_FRACTION).roundToInt())
        } else if (child is MathNode.Sub) {
            val prevBelow = if (j > pair.contentStart && realP[j - 1] != null) (realP[j - 1]!!.height - realAxis[j - 1]) else maxBelow
            maxBelow = maxOf(maxBelow, prevBelow + (p.height * SUB_DROP_FRACTION).roundToInt())
        } else {
            maxAbove = maxOf(maxAbove, realAxis[j])
            maxBelow = maxOf(maxBelow, p.height - realAxis[j])
        }
        missingP[j]?.let { mb ->
            maxAbove = maxOf(maxAbove, mb.height / 2)
            maxBelow = maxOf(maxBelow, mb.height - mb.height / 2)
        }
    }
    return maxAbove to maxBelow
}

private fun referenceAtomVerticalSpan(
    nodeIndex: Int,
    analysis: RowAnalysis,
    topRelAxis: IntArray,
    realP: Array<Placeable?>,
    missingP: Map<Int, Placeable>,
    minHeightPx: Int,
): Pair<Int, Int> {
    val binding = analysis.postfixBindings[nodeIndex]
    if (binding != null && binding.hasBase) {
        val refIdx = binding.heightRefIdx
        val refP = realP.getOrNull(refIdx)
        if (refP != null) return topRelAxis[refIdx] to refP.height
    }
    missingP[nodeIndex]?.let { mb -> return (-mb.height / 2) to mb.height }
    return (-minHeightPx / 2) to minHeightPx
}

private fun computeRowWidth(
    n: Int,
    realP: Array<Placeable?>,
    missingP: Map<Int, Placeable>,
    ghostOpenP: Map<Int, Placeable>,
    ghostCloseP: Map<Int, Placeable>,
    missingGapPx: Int,
): Int {
    var total = 0
    for (i in 0 until n) total += realP[i]?.width ?: 0
    for ((_, mb) in missingP) total += mb.width + missingGapPx
    for ((_, gp) in ghostOpenP) total += gp.width
    for ((_, gp) in ghostCloseP) total += gp.width
    return total
}

@Composable
internal fun AutoParenGlyph(
    isOpen: Boolean,
    isGhost: Boolean,
    color: Color,
    scale: Float,
    modifier: Modifier = Modifier,
) {
    val drawColor = if (isGhost) color.copy(alpha = 0.34f) else color
    val widthDp = (9f * scale).coerceIn(7f, 12f).dp
    val strokeDp = (1.6f * scale).coerceAtLeast(1.2f).dp
    Canvas(modifier = modifier.width(widthDp).fillMaxHeight()) {
        val strokePx = strokeDp.toPx()
        val w = size.width
        val h = size.height
        val padY = 1.5f
        val path = Path().apply {
            if (isOpen) {
                moveTo(w - 1.5f, padY)
                quadraticTo(1.5f, h * 0.5f, w - 1.5f, h - padY)
            } else {
                moveTo(1.5f, padY)
                quadraticTo(w - 1.5f, h * 0.5f, 1.5f, h - padY)
            }
        }
        drawPath(path, drawColor, style = Stroke(strokePx, cap = StrokeCap.Round))
    }
}

@Composable
internal fun MissingBasePlaceholder(
    fontSize: TextUnit,
    isActive: Boolean,
    highlightEmpty: Boolean,
    modifier: Modifier = Modifier,
) {
    val primary = MaterialTheme.colorScheme.primary
    val outline = MaterialTheme.colorScheme.outlineVariant
    val color = when {
        isActive -> primary
        highlightEmpty -> primary
        else -> outline
    }
    val minW = (fontSize.value * 0.78f).coerceAtLeast(16f).dp
    val minH = (fontSize.value * 1.05f).coerceAtLeast(20f).dp
    Box(
        modifier = modifier
            .defaultMinSize(minWidth = minW, minHeight = minH)
            .drawBehind {
                drawRoundRect(
                    color = color,
                    cornerRadius = CornerRadius(4.dp.toPx()),
                    style = Stroke(
                        width = if (isActive) 1.5.dp.toPx() else 1.2.dp.toPx(),
                        pathEffect = PathEffect.dashPathEffect(floatArrayOf(5f, 4f)),
                    ),
                )
            }
            .padding(horizontal = 3.dp, vertical = 1.dp),
    )
}
