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
import androidx.compose.ui.layout.layoutId
import androidx.compose.ui.layout.onGloballyPositioned
import androidx.compose.ui.platform.LocalDensity
import androidx.compose.ui.unit.TextUnit
import androidx.compose.ui.unit.dp
import androidx.compose.ui.unit.sp
import org.rustmath.editor.analysis.RowAnalyzer
import org.rustmath.editor.engine.EditorCommand
import org.rustmath.editor.model.NormalizedRange
import org.rustmath.editor.model.RowNode
import org.rustmath.editor.model.SlotPath
import org.rustmath.model.LocaleDto

/**
 * Shared render context threaded through the formula tree so layout metrics never shift
 * when the cursor moves or selection changes, and bound-variable scope (`e`/`i`) propagates cleanly.
 */
internal data class FormulaRenderContext(
    val baseFontSize: TextUnit,
    val textColor: Color,
    val editable: Boolean,
    val selection: NormalizedRange?,
    val highlightEmptySlots: Boolean,
    val caretMap: CaretMap?,
    val locale: LocaleDto,
    val onStructureAction: ((EditorCommand) -> Unit)?,
    val addRowLabel: String,
    val addColumnLabel: String,
    val boundVars: Set<String> = emptySet(),
    val inBoundVarSlot: Boolean = false,
    val onInspectBounds: ((String, Rect) -> Unit)?,
)

internal fun FormulaRenderContext.fontSizeFor(depth: Int, scriptLevel: Int): TextUnit =
    (baseFontSize.value * FormulaLayoutMetrics.scaleFor(depth, scriptLevel)).coerceAtLeast(12f).sp

internal fun FormulaRenderContext.isCursorInSlot(slotPath: SlotPath): Boolean =
    editable && selection != null && slotPath.isPrefixOf(selection.path)

/**
 * Renders a [RowNode] with 3-pass layout (regular -> auto-sized fluid/ghost parens -> raised `Sup`/`Sub`),
 * zero-layout-shift active-slot and selection highlights, and unclipped canvas-local [CaretMap] registration.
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
    val scale = FormulaLayoutMetrics.scaleFor(depth, scriptLevel)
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

    val analysis = remember(row) { RowAnalyzer.analyze(row) }
    val forbidden = analysis.forbiddenCaretIndices
    val nominalCaretHeightPx = with(LocalDensity.current) { (fontSize * 1.18f).toPx() }
    val geometryHolder = remember(path) { RowGeometryHolder() }
    val onGeometry = rememberRowGeometryCallback(caretMap, path, row.size, forbidden, nominalCaretHeightPx, geometryHolder)
    val positionMod = rowMod.registerRowPosition(caretMap, path, row.size, forbidden, nominalCaretHeightPx, geometryHolder)

    FormulaThreePassRowLayout(
        row = row,
        analysis = analysis,
        fontSize = fontSize,
        onGeometryLaidOut = onGeometry,
        modifier = positionMod,
    ) {
        row.children.forEachIndexed { idx, child ->
            val binding = analysis.postfixBindings[idx]
            if (binding != null && !binding.hasBase) {
                val activeBase = isActiveSlot && sel.isEmpty && sel.start == idx
                MissingBasePlaceholder(
                    fontSize = fontSize,
                    isActive = activeBase,
                    highlightEmpty = ctx.highlightEmptySlots,
                    modifier = Modifier
                        .layoutId(RowLayoutTag.MissingBase(idx))
                        .reportBounds("missing_base:${pathTag(path)}#$idx", ctx.onInspectBounds),
                )
            }
            val extraBound = analysis.boundVarsAtChild[idx]
            val childCtx = if (extraBound != null) ctx.copy(boundVars = ctx.boundVars + extraBound) else ctx
            val isSelected = isActiveSlot && !sel.isEmpty && idx in sel.start until sel.end
            val isEdge = isSelected && (idx == sel.start || idx == sel.end - 1)
            AxisPreservingWrapper(
                modifier = Modifier
                    .layoutId(RowLayoutTag.Real(idx))
                    .selectionHighlight(isSelected, isEdge, primaryContainer),
            ) {
                MathNodeView(
                    node = child,
                    parentPath = path,
                    nodeIndex = idx,
                    depth = depth,
                    scriptLevel = scriptLevel,
                    ctx = childCtx,
                    prevNode = row.children.getOrNull(idx - 1),
                )
            }
        }
        analysis.parenPairs.forEachIndexed { pairIdx, pair ->
            if (pair.hasGhostOpen) {
                AutoParenGlyph(
                    isOpen = true,
                    isGhost = true,
                    color = ctx.textColor,
                    scale = scale,
                    modifier = Modifier
                        .layoutId(RowLayoutTag.GhostOpen(pairIdx))
                        .reportBounds("ghost_open:${pathTag(path)}#$pairIdx", ctx.onInspectBounds),
                )
            }
            if (pair.hasGhostClose) {
                AutoParenGlyph(
                    isOpen = false,
                    isGhost = true,
                    color = ctx.textColor,
                    scale = scale,
                    modifier = Modifier
                        .layoutId(RowLayoutTag.GhostClose(pairIdx))
                        .reportBounds("ghost_close:${pathTag(path)}#$pairIdx", ctx.onInspectBounds),
                )
            }
        }
    }
}

@Composable
private fun rememberRowGeometryCallback(
    caretMap: CaretMap?,
    path: SlotPath,
    rowSize: Int,
    forbidden: Set<Int>,
    nominalCaretHeightPx: Float,
    holder: RowGeometryHolder,
): ((RowLayoutGeometry) -> Unit)? = remember(caretMap, path, rowSize, forbidden, nominalCaretHeightPx, holder) {
    if (caretMap == null) {
        null
    } else {
        { geom: RowLayoutGeometry ->
            holder.geometry = geom
            val lastRect = holder.lastLocalRect
            if (lastRect != null && geom.childRects.size == rowSize) {
                holder.publishedGeometry = geom
                holder.publishedForSize = rowSize
                holder.publishedForbidden = forbidden
                caretMap.registerRowCarets(path, buildRowCaretAnchors(path, lastRect, geom, forbidden, nominalCaretHeightPx))
            }
        }
    }
}

private fun Modifier.registerRowPosition(
    caretMap: CaretMap?,
    path: SlotPath,
    rowSize: Int,
    forbidden: Set<Int>,
    nominalCaretHeightPx: Float,
    holder: RowGeometryHolder,
): Modifier = if (caretMap != null) {
    onGloballyPositioned { coords ->
        val localRect = caretMap.localRectOf(coords) ?: return@onGloballyPositioned
        val prevRect = holder.lastLocalRect
        val geom = holder.geometry
        if (prevRect != null && rectMatchesApprox(prevRect, localRect) &&
            holder.publishedForSize == rowSize &&
            holder.publishedForbidden == forbidden &&
            holder.publishedGeometry == geom
        ) {
            return@onGloballyPositioned
        }
        holder.lastLocalRect = localRect
        caretMap.registerSlot(SlotBounds(path, rect = localRect, isEmpty = false))
        if (geom != null && geom.childRects.size == rowSize) {
            holder.publishedGeometry = geom
            holder.publishedForSize = rowSize
            holder.publishedForbidden = forbidden
            caretMap.registerRowCarets(path, buildRowCaretAnchors(path, localRect, geom, forbidden, nominalCaretHeightPx))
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
    var publishedGeometry: RowLayoutGeometry? = null
    var lastLocalRect: Rect? = null
    var publishedForSize: Int = -1
    var publishedForbidden: Set<Int> = emptySet()
}

private class EmptyRectHolder {
    var rect: Rect? = null
}

/**
 * Computes canvas-local caret anchors centered strictly on this row's [RowLayoutGeometry.axisY]
 * with [nominalCaretHeightPx], preventing main-row carets from floating up into adjacent `Sup`
 * nodes or sinking into `Sub` nodes after exiting scripts.
 */
private fun buildRowCaretAnchors(
    path: SlotPath,
    rowRect: Rect,
    geom: RowLayoutGeometry,
    forbidden: Set<Int>,
    nominalCaretHeightPx: Float,
): List<CaretAnchor> {
    val localChildRects = geom.childRects
    val count = localChildRects.size
    val anchors = ArrayList<CaretAnchor>(count + 1)
    val ox = rowRect.left
    val oy = rowRect.top
    val axisY = oy + geom.axisY
    val halfH = nominalCaretHeightPx * 0.5f

    for (i in 0..count) {
        if (i in forbidden) continue
        val missingBase = geom.missingBaseRects[i]
        if (missingBase != null) {
            val centerX = ox + (missingBase.left + missingBase.right) * 0.5f
            val mbTop = oy + missingBase.top
            val mbBottom = oy + missingBase.bottom
            val mbH = (mbBottom - mbTop).coerceAtMost(nominalCaretHeightPx)
            val mbMid = (mbTop + mbBottom) * 0.5f
            anchors.add(CaretAnchor(path, i, centerX, mbMid - mbH * 0.5f, mbMid + mbH * 0.5f))
            continue
        }
        val x = when {
            count == 0 -> ox
            i == 0 -> ox + localChildRects[0].left
            i == count -> ox + localChildRects[count - 1].right
            else -> ox + (localChildRects[i - 1].right + localChildRects[i].left) * 0.5f
        }
        anchors.add(CaretAnchor(path, i, x, axisY - halfH, axisY + halfH))
    }
    return anchors
}
