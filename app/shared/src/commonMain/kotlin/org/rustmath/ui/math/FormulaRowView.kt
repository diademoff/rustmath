package org.rustmath.ui.math

import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.defaultMinSize
import androidx.compose.foundation.layout.padding
import androidx.compose.material3.MaterialTheme
import androidx.compose.runtime.Composable
import androidx.compose.runtime.remember
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.draw.drawBehind
import androidx.compose.ui.geometry.CornerRadius
import androidx.compose.ui.geometry.Offset
import androidx.compose.ui.geometry.Rect
import androidx.compose.ui.geometry.Size
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.graphics.PathEffect
import androidx.compose.ui.graphics.drawscope.Stroke
import androidx.compose.ui.layout.onGloballyPositioned
import androidx.compose.ui.platform.LocalDensity
import androidx.compose.ui.unit.TextUnit
import androidx.compose.ui.unit.dp
import androidx.compose.ui.unit.sp
import org.rustmath.editor.model.NormalizedRange
import org.rustmath.editor.model.RowNode
import org.rustmath.editor.model.SlotPath

/**
 * Shared render context threaded through the formula tree so layout metrics never shift
 * when the cursor moves or selection changes.
 */
internal data class FormulaRenderContext(
    val baseFontSize: TextUnit,
    val textColor: Color,
    val editable: Boolean,
    val selection: NormalizedRange?,
    val highlightEmptySlots: Boolean,
    val caretMap: CaretMap?,
    val onInspectBounds: ((String, Rect) -> Unit)?,
)

internal fun FormulaRenderContext.fontSizeFor(depth: Int, scriptLevel: Int): TextUnit =
    (baseFontSize.value * FormulaLayoutMetrics.scaleFor(depth, scriptLevel)).coerceAtLeast(12f).sp

/**
 * Renders a [RowNode] with zero-layout-shift active-slot and selection highlights,
 * and publishes unclipped canvas-local slot bounds and caret anchors when [FormulaRenderContext.caretMap] is set.
 */
@Composable
internal fun MathRowView(
    row: RowNode,
    path: SlotPath,
    depth: Int,
    ctx: FormulaRenderContext,
    scriptLevel: Int = 0,
    modifier: Modifier = Modifier,
) {
    val fontSize = ctx.fontSizeFor(depth, scriptLevel)
    val sel = ctx.selection
    val isActiveSlot = ctx.editable && sel != null && sel.path == path
    val primaryColor = MaterialTheme.colorScheme.primary
    val primaryContainer = MaterialTheme.colorScheme.primaryContainer
    val caretMap = if (ctx.editable) ctx.caretMap else null

    val rowMod = modifier
        .activeSlotHighlight(isActiveSlot && !path.isRoot && !row.isEmpty, primaryColor, primaryContainer)
        .reportBounds("slot:${pathTag(path)}", ctx.onInspectBounds)

    if (row.isEmpty) {
        EmptySlotBox(path, fontSize, isActiveSlot, ctx.highlightEmptySlots, caretMap, rowMod)
        return
    }

    val maxCaretHeightPx = with(LocalDensity.current) { (fontSize * 1.35f).toPx() }
    val geometryHolder = remember(path) { RowGeometryHolder() }
    val onGeometry = rememberRowGeometryCallback(caretMap, path, row.size, maxCaretHeightPx, geometryHolder)
    val positionMod = rowMod.registerRowPosition(caretMap, path, row.size, maxCaretHeightPx, geometryHolder)

    MathAxisRowLayout(onGeometryLaidOut = onGeometry, modifier = positionMod) {
        row.children.forEachIndexed { idx, child ->
            val isSelected = isActiveSlot && !sel.isEmpty && idx in sel.start until sel.end
            val isEdge = isSelected && (idx == sel.start || idx == sel.end - 1)
            AxisPreservingWrapper(modifier = Modifier.selectionHighlight(isSelected, isEdge, primaryContainer)) {
                MathNodeView(child, path, idx, depth, scriptLevel, ctx)
            }
        }
    }
}

@Composable
private fun rememberRowGeometryCallback(
    caretMap: CaretMap?,
    path: SlotPath,
    rowSize: Int,
    maxCaretHeightPx: Float,
    holder: RowGeometryHolder,
): ((RowLayoutGeometry) -> Unit)? = remember(caretMap, path, rowSize, maxCaretHeightPx, holder) {
    if (caretMap == null) {
        null
    } else {
        { geom: RowLayoutGeometry ->
            holder.geometry = geom
            val lastRect = holder.lastLocalRect
            if (lastRect != null && geom.childRects.size == rowSize) {
                caretMap.registerRowCarets(path, buildRowCaretAnchors(path, lastRect, geom, maxCaretHeightPx))
            }
        }
    }
}

private fun Modifier.registerRowPosition(
    caretMap: CaretMap?,
    path: SlotPath,
    rowSize: Int,
    maxCaretHeightPx: Float,
    holder: RowGeometryHolder,
): Modifier = if (caretMap != null) {
    onGloballyPositioned { coords ->
        val localRect = caretMap.localRectOf(coords) ?: return@onGloballyPositioned
        val prevRect = holder.lastLocalRect
        // Skip redundant allocations during ancestor scrolling when canvas-local rect did not move.
        if (prevRect != null && rectMatchesApprox(prevRect, localRect) && holder.publishedForSize == rowSize) {
            return@onGloballyPositioned
        }
        holder.lastLocalRect = localRect
        caretMap.registerSlot(SlotBounds(path, rect = localRect, isEmpty = false))
        val geom = holder.geometry
        if (geom != null && geom.childRects.size == rowSize) {
            holder.publishedForSize = rowSize
            caretMap.registerRowCarets(path, buildRowCaretAnchors(path, localRect, geom, maxCaretHeightPx))
        }
    }
} else {
    this
}

@Composable
private fun EmptySlotBox(
    path: SlotPath,
    fontSize: TextUnit,
    isActiveSlot: Boolean,
    highlightEmptySlots: Boolean,
    caretMap: CaretMap?,
    modifier: Modifier,
) {
    val primaryColor = MaterialTheme.colorScheme.primary
    val outlineVariant = MaterialTheme.colorScheme.outlineVariant
    val emptyTint = if (highlightEmptySlots) primaryColor else outlineVariant
    val minW = (fontSize.value * 0.9f).coerceAtLeast(18f).dp
    val minH = (fontSize.value * 1.15f).coerceAtLeast(24f).dp
    val lastRectHolder = remember(path) { EmptyRectHolder() }

    val positionedMod = if (caretMap != null) {
        modifier.onGloballyPositioned { coords ->
            val rect = caretMap.localRectOf(coords) ?: return@onGloballyPositioned
            val prev = lastRectHolder.rect
            if (prev != null && rectMatchesApprox(prev, rect)) return@onGloballyPositioned
            lastRectHolder.rect = rect
            caretMap.registerSlot(SlotBounds(path, rect = rect, isEmpty = true))
            val caretX = (rect.left + rect.right) * 0.5f
            val insetY = (rect.height * 0.14f).coerceAtLeast(2f)
            caretMap.registerRowCarets(
                path,
                listOf(CaretAnchor(path, 0, caretX, rect.top + insetY, rect.bottom - insetY)),
            )
        }
    } else {
        modifier
    }

    Box(
        contentAlignment = Alignment.Center,
        modifier = positionedMod
            .defaultMinSize(minWidth = minW, minHeight = minH)
            .drawBehind {
                drawRoundRect(
                    color = if (isActiveSlot) primaryColor else emptyTint,
                    cornerRadius = CornerRadius(5.dp.toPx()),
                    style = Stroke(
                        width = if (isActiveSlot) 1.5.dp.toPx() else 1.2.dp.toPx(),
                        pathEffect = PathEffect.dashPathEffect(floatArrayOf(6f, 4f)),
                    ),
                )
            }
            .padding(horizontal = 4.dp, vertical = 2.dp),
    ) {}
}

private fun Modifier.activeSlotHighlight(
    active: Boolean,
    primaryColor: Color,
    primaryContainer: Color,
): Modifier = if (active) {
    // Active-slot highlight is strictly drawn behind content (zero padding/border layout shift).
    drawBehind {
        val padX = 2.5.dp.toPx()
        val padY = 1.dp.toPx()
        val radius = CornerRadius(5.dp.toPx())
        val topLeft = Offset(-padX, -padY)
        val boxSize = Size(size.width + padX * 2f, size.height + padY * 2f)
        drawRoundRect(primaryContainer.copy(alpha = 0.24f), topLeft, boxSize, radius)
        drawRoundRect(primaryColor.copy(alpha = 0.45f), topLeft, boxSize, radius, style = Stroke(1.dp.toPx()))
    }
} else {
    this
}

private fun Modifier.selectionHighlight(
    selected: Boolean,
    roundedEdge: Boolean,
    primaryContainer: Color,
): Modifier = if (selected) {
    drawBehind {
        drawRoundRect(
            color = primaryContainer.copy(alpha = 0.72f),
            cornerRadius = CornerRadius(if (roundedEdge) 5.dp.toPx() else 0f),
        )
    }
} else {
    this
}

private class RowGeometryHolder {
    var geometry: RowLayoutGeometry? = null
    var lastLocalRect: Rect? = null
    var publishedForSize: Int = -1
}

private class EmptyRectHolder {
    var rect: Rect? = null
}

private fun buildRowCaretAnchors(
    path: SlotPath,
    rowRect: Rect,
    geom: RowLayoutGeometry,
    maxCaretHeightPx: Float,
): List<CaretAnchor> {
    val localChildRects = geom.childRects
    val count = localChildRects.size
    val anchors = ArrayList<CaretAnchor>(count + 1)
    val ox = rowRect.left
    val oy = rowRect.top
    val axisY = oy + geom.axisY

    for (i in 0..count) {
        val (x, rawTop, rawBottom) = when {
            count == 0 -> Triple(ox, rowRect.top, rowRect.bottom)
            i == 0 -> {
                val first = localChildRects[0]
                Triple(ox + first.left, oy + first.top, oy + first.bottom)
            }

            i == count -> {
                val last = localChildRects[count - 1]
                Triple(ox + last.right, oy + last.top, oy + last.bottom)
            }

            else -> {
                val leftChild = localChildRects[i - 1]
                val rightChild = localChildRects[i]
                val midX = ox + (leftChild.right + rightChild.left) * 0.5f
                Triple(midX, oy + minOf(leftChild.top, rightChild.top), oy + maxOf(leftChild.bottom, rightChild.bottom))
            }
        }
        // Clamp tall multi-story spans around the row's math axis so visual caret and Voronoi hit band match.
        val clampedH = (rawBottom - rawTop).coerceAtMost(maxCaretHeightPx)
        val centerY = if (rawBottom - rawTop > maxCaretHeightPx) axisY else (rawTop + rawBottom) * 0.5f
        anchors.add(CaretAnchor(path, i, x, centerY - clampedH * 0.5f, centerY + clampedH * 0.5f))
    }
    return anchors
}
