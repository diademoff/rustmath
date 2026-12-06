package org.rustmath.ui.math

import androidx.compose.foundation.Canvas
import androidx.compose.foundation.background
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.shape.RoundedCornerShape
import androidx.compose.runtime.Composable
import androidx.compose.runtime.remember
import androidx.compose.ui.Modifier
import androidx.compose.ui.geometry.Rect
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.graphics.Path
import androidx.compose.ui.graphics.StrokeCap
import androidx.compose.ui.graphics.StrokeJoin
import androidx.compose.ui.graphics.drawscope.Stroke
import androidx.compose.ui.layout.AlignmentLine
import androidx.compose.ui.layout.HorizontalAlignmentLine
import androidx.compose.ui.layout.Layout
import androidx.compose.ui.layout.MeasurePolicy
import androidx.compose.ui.layout.Placeable
import androidx.compose.ui.layout.onGloballyPositioned
import androidx.compose.ui.layout.positionInRoot
import androidx.compose.ui.unit.Constraints
import androidx.compose.ui.unit.Dp
import androidx.compose.ui.unit.dp
import androidx.compose.ui.unit.toSize
import org.rustmath.editor.model.SlotPath
import kotlin.math.roundToInt

/**
 * TeX-style mathematical axis alignment line (`HorizontalAlignmentLine`).
 *
 * Every math construct exports its exact mathematical axis:
 * - Fraction -> vertical center of the vinculum bar
 * - Power -> mathematical axis of its base
 * - Sqrt / NthRoot -> mathematical axis of its radicand
 * - Token / Parens / Abs / System -> vertical center of its content
 */
val MathAxis = HorizontalAlignmentLine(::minOf)

internal data class RowLayoutGeometry(
    val childRects: List<Rect>,
    val axisY: Float,
    val missingBaseRects: Map<Int, Rect> = emptyMap(),
)

internal fun Placeable.mathAxisOrCenter(): Int {
    val line = this[MathAxis]
    return if (line == AlignmentLine.Unspecified) height / 2 else line
}

/**
 * Test/debug inspection hook reporting unclipped root-space bounds (`positionInRoot` + `size`)
 * so scroll containers never distort inspected node geometry.
 */
internal fun Modifier.reportBounds(
    tag: String,
    inspector: ((String, Rect) -> Unit)?,
): Modifier = if (inspector != null) {
    this.onGloballyPositioned { coords ->
        if (coords.isAttached) {
            inspector(tag, Rect(coords.positionInRoot(), coords.size.toSize()))
        }
    }
} else {
    this
}

internal fun pathTag(path: SlotPath): String =
    if (path.isRoot) "root" else path.steps.joinToString(".") { "${it.nodeIndex}_${it.slotIndex}" }

private val AxisPreservingPolicy = MeasurePolicy { measurables, constraints ->
    val p = measurables.first().measure(constraints.copy(minWidth = 0, minHeight = 0))
    val axis = p.mathAxisOrCenter()
    layout(p.width, p.height, alignmentLines = mapOf(MathAxis to axis)) {
        p.placeRelative(0, 0)
    }
}

/**
 * Places children horizontally so every child's [MathAxis] sits on the exact same vertical line,
 * exporting that shared axis upward and optionally reporting local child bounds for [CaretMap].
 */
@Composable
internal fun MathAxisRowLayout(
    modifier: Modifier = Modifier,
    onGeometryLaidOut: ((RowLayoutGeometry) -> Unit)? = null,
    content: @Composable () -> Unit,
) {
    val policy = remember(onGeometryLaidOut) {
        MeasurePolicy { measurables, constraints ->
            val loose = constraints.copy(minWidth = 0, minHeight = 0)
            val placeables = measurables.map { it.measure(loose) }
            if (placeables.isEmpty()) {
                onGeometryLaidOut?.invoke(RowLayoutGeometry(emptyList(), 0f))
                return@MeasurePolicy layout(0, 0, alignmentLines = mapOf(MathAxis to 0)) {}
            }

            val axes = placeables.map { it.mathAxisOrCenter() }
            val maxAbove = axes.maxOrNull() ?: 0
            val maxBelow = placeables.indices.maxOf { i -> placeables[i].height - axes[i] }
            val totalWidth = placeables.sumOf { it.width }
            val totalHeight = maxAbove + maxBelow

            layout(totalWidth, totalHeight, alignmentLines = mapOf(MathAxis to maxAbove)) {
                // Allocate inside placement so repeated re-placements without remeasure never duplicate rects.
                val childRects = ArrayList<Rect>(placeables.size)
                var x = 0
                for (i in placeables.indices) {
                    val p = placeables[i]
                    val y = maxAbove - axes[i]
                    p.placeRelative(x, y)
                    childRects.add(Rect(x.toFloat(), y.toFloat(), (x + p.width).toFloat(), (y + p.height).toFloat()))
                    x += p.width
                }
                onGeometryLaidOut?.invoke(RowLayoutGeometry(childRects, maxAbove.toFloat()))
            }
        }
    }
    Layout(content = content, modifier = modifier, measurePolicy = policy)
}

/**
 * Single-child wrapper that preserves the inner child's [MathAxis] alignment line.
 */
@Composable
internal fun AxisPreservingWrapper(
    modifier: Modifier = Modifier,
    content: @Composable () -> Unit,
) {
    Layout(content = content, modifier = modifier, measurePolicy = AxisPreservingPolicy)
}

@Composable
internal fun FractionAxisLayout(
    barColor: Color,
    vGapDp: Dp,
    hPadDp: Dp,
    barHeightDp: Dp,
    nodeTag: String,
    numPath: SlotPath? = null,
    denPath: SlotPath? = null,
    caretMap: CaretMap? = null,
    onInspectBounds: ((String, Rect) -> Unit)? = null,
    numerator: @Composable () -> Unit,
    denominator: @Composable () -> Unit,
) {
    val bandsHolder = remember(numPath, denPath) { FractionBandsHolder() }
    val policy = rememberFractionMeasurePolicy(vGapDp, hPadDp, barHeightDp, bandsHolder, numPath, denPath, caretMap)
    val bandMod = if (caretMap != null && numPath != null && denPath != null) {
        Modifier.onGloballyPositioned { coords ->
            val fracRect = caretMap.localRectOf(coords) ?: return@onGloballyPositioned
            bandsHolder.updateRectAndPublish(fracRect, numPath, denPath, caretMap)
        }
    } else {
        Modifier
    }

    Layout(
        content = {
            Box(Modifier.reportBounds("frac_num:$nodeTag", onInspectBounds)) { numerator() }
            Box(
                Modifier
                    .background(barColor, RoundedCornerShape(1.dp))
                    .reportBounds("frac_bar:$nodeTag", onInspectBounds),
            )
            Box(Modifier.reportBounds("frac_den:$nodeTag", onInspectBounds)) { denominator() }
        },
        modifier = Modifier
            .padding(horizontal = 3.dp)
            .reportBounds("frac:$nodeTag", onInspectBounds)
            .then(bandMod),
        measurePolicy = policy,
    )
}

@Composable
private fun rememberFractionMeasurePolicy(
    vGapDp: Dp,
    hPadDp: Dp,
    barHeightDp: Dp,
    bandsHolder: FractionBandsHolder,
    numPath: SlotPath?,
    denPath: SlotPath?,
    caretMap: CaretMap?,
): MeasurePolicy = remember(vGapDp, hPadDp, barHeightDp, bandsHolder, numPath, denPath, caretMap) {
    MeasurePolicy { measurables, constraints ->
        val loose = constraints.copy(minWidth = 0, minHeight = 0)
        val numP = measurables[0].measure(loose)
        val denP = measurables[2].measure(loose)
        val vGap = vGapDp.roundToPx()
        val hPad = hPadDp.roundToPx()
        val barH = barHeightDp.roundToPx().coerceAtLeast(2)
        val width = maxOf(numP.width, denP.width) + hPad * 2
        val barP = measurables[1].measure(Constraints.fixed(width = width, height = barH))
        val barY = numP.height + vGap
        val height = barY + barH + vGap + denP.height
        val axisY = barY + barH / 2

        layout(width, height, alignmentLines = mapOf(MathAxis to axisY)) {
            numP.placeRelative((width - numP.width) / 2, 0)
            barP.placeRelative(0, barY)
            denP.placeRelative((width - denP.width) / 2, barY + barH + vGap)
            bandsHolder.updateBarAndPublish(barY.toFloat(), (barY + barH).toFloat(), numPath, denPath, caretMap)
        }
    }
}

private class FractionBandsHolder {
    private var barTop: Float = 0f
    private var barBottom: Float = 0f
    private var lastFracRect: Rect? = null

    fun updateRectAndPublish(fracRect: Rect, numPath: SlotPath, denPath: SlotPath, caretMap: CaretMap) {
        val prev = lastFracRect
        if (prev != null && rectMatchesApprox(prev, fracRect)) return
        lastFracRect = fracRect
        publish(fracRect, numPath, denPath, caretMap)
    }

    fun updateBarAndPublish(
        newBarTop: Float,
        newBarBottom: Float,
        numPath: SlotPath?,
        denPath: SlotPath?,
        caretMap: CaretMap?,
    ) {
        barTop = newBarTop
        barBottom = newBarBottom
        val rect = lastFracRect ?: return
        if (caretMap != null && numPath != null && denPath != null) {
            publish(rect, numPath, denPath, caretMap)
        }
    }

    private fun publish(fracRect: Rect, numPath: SlotPath, denPath: SlotPath, caretMap: CaretMap) {
        if (barBottom <= barTop) return
        caretMap.registerSlotHitArea(numPath, Rect(fracRect.left, fracRect.top, fracRect.right, fracRect.top + barTop))
        caretMap.registerSlotHitArea(denPath, Rect(fracRect.left, fracRect.top + barBottom, fracRect.right, fracRect.bottom))
    }
}

/**
 * Draws the radical hook and overbar sized directly from measured `degree` and `radicand`,
 * guaranteeing zero collision between degree and radical check.
 */
@Composable
internal fun RadicalAxisLayout(
    strokeColor: Color,
    scale: Float,
    nodeTag: String,
    onInspectBounds: ((String, Rect) -> Unit)?,
    degree: (@Composable () -> Unit)?,
    radicand: @Composable () -> Unit,
) {
    val hookWidthDp = (14f * scale).coerceAtLeast(11f).dp
    val topBarPadDp = (4.5f * scale).coerceAtLeast(3f).dp
    val strokeWidthDp = (1.6f * scale).coerceAtLeast(1.2f).dp
    val hasDegree = degree != null
    val policy = remember(hookWidthDp, topBarPadDp, strokeWidthDp, hasDegree) {
        MeasurePolicy { measurables, constraints ->
            val loose = constraints.copy(minWidth = 0, minHeight = 0)
            val degP = measurables[0].measure(loose)
            val radP = measurables[1].measure(loose)
            val hookPx = hookWidthDp.roundToPx()
            val topPadPx = topBarPadDp.roundToPx() + strokeWidthDp.roundToPx()
            val degOffsetX = if (hasDegree) (degP.width - (hookPx * 0.32f).roundToInt()).coerceAtLeast(0) else 0
            val radX = degOffsetX + hookPx + 2
            val radY = maxOf(topPadPx, if (hasDegree) (degP.height * 0.35f).roundToInt() else topPadPx)
            val radicalW = hookPx + 2 + radP.width
            val radicalH = radP.height + topPadPx
            val canvasP = measurables[2].measure(Constraints.fixed(width = radicalW, height = radicalH))

            layout(degOffsetX + radicalW, radY + radP.height, alignmentLines = mapOf(MathAxis to radY + radP.mathAxisOrCenter())) {
                canvasP.placeRelative(degOffsetX, radY - topPadPx)
                if (hasDegree) {
                    val degY = (radY - topPadPx + (radicalH * 0.44f).roundToInt() - degP.height).coerceAtLeast(0)
                    degP.placeRelative(0, degY)
                }
                radP.placeRelative(radX, radY)
            }
        }
    }

    Layout(
        content = {
            Box(Modifier.reportBounds("root_deg:$nodeTag", onInspectBounds)) { degree?.invoke() }
            Box(Modifier.padding(end = 3.dp).reportBounds("root_rad:$nodeTag", onInspectBounds)) { radicand() }
            RadicalSymbolCanvas(strokeColor, strokeWidthDp, hookWidthDp)
        },
        modifier = Modifier
            .padding(horizontal = 2.dp)
            .reportBounds("root:$nodeTag", onInspectBounds),
        measurePolicy = policy,
    )
}

@Composable
private fun RadicalSymbolCanvas(
    strokeColor: Color,
    strokeWidthDp: Dp,
    hookWidthDp: Dp,
) {
    Canvas(Modifier) {
        val strokePx = strokeWidthDp.toPx()
        val hookW = hookWidthDp.toPx()
        val topY = strokePx * 0.9f
        val h = size.height
        val path = Path().apply {
            moveTo(1f, h * 0.56f)
            lineTo(hookW * 0.30f, h * 0.48f)
            lineTo(hookW * 0.58f, h - strokePx)
            lineTo(hookW, topY)
            lineTo(size.width, topY)
        }
        drawPath(path, strokeColor, style = Stroke(strokePx, cap = StrokeCap.Round, join = StrokeJoin.Round))
    }
}
