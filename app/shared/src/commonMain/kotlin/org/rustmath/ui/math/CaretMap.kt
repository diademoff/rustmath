package org.rustmath.ui.math

import androidx.compose.runtime.Stable
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableIntStateOf
import androidx.compose.runtime.setValue
import androidx.compose.ui.geometry.Offset
import androidx.compose.ui.geometry.Rect
import androidx.compose.ui.layout.LayoutCoordinates
import org.rustmath.editor.analysis.RowAnalyzer
import org.rustmath.editor.model.Cursor
import org.rustmath.editor.model.NormalizedRange
import org.rustmath.editor.model.RowNode
import org.rustmath.editor.model.SlotPath
import org.rustmath.editor.model.TreeOps
import kotlin.math.abs

/**
 * Exact canvas-local coordinate of one valid cursor position inside [MathFormulaView].
 */
data class CaretAnchor(
    val path: SlotPath,
    val index: Int,
    val x: Float,
    val yTop: Float,
    val yBottom: Float,
) {
    val midY: Float get() = (yTop + yBottom) * 0.5f

    fun toRect(halfWidthPx: Float = 1.5f): Rect =
        Rect(left = x - halfWidthPx, top = yTop, right = x + halfWidthPx, bottom = yBottom)

    fun matchesApprox(other: CaretAnchor, eps: Float = 0.5f): Boolean =
        path == other.path &&
            index == other.index &&
            abs(x - other.x) <= eps &&
            abs(yTop - other.yTop) <= eps &&
            abs(yBottom - other.yBottom) <= eps
}

/**
 * Measured unclipped canvas-local bounding box of one [RowNode] slot inside [MathFormulaView].
 */
data class SlotBounds(
    val path: SlotPath,
    val rect: Rect,
    val isEmpty: Boolean,
) {
    val depth: Int get() = path.depth

    fun matchesApprox(other: SlotBounds, eps: Float = 0.5f): Boolean =
        path == other.path &&
            isEmpty == other.isEmpty &&
            rectMatchesApprox(rect, other.rect, eps)
}

/**
 * Pure canvas-local geometric index of every slot and caret position in a rendered formula.
 *
 * All stored coordinates are unclipped and relative to [MathFormulaView], so horizontal or
 * vertical ancestor scrolling never clips or invalidates anchors. Annotated [@Stable] because
 * every public snapshot reader touches [version], which increments on every geometric mutation.
 */
@Stable
class CaretMap {
    private val slotsByPath = linkedMapOf<SlotPath, SlotBounds>()
    private val hitAreasByPath = linkedMapOf<SlotPath, Rect>()
    private val anchorsByPath = linkedMapOf<SlotPath, List<CaretAnchor>>()
    private var canvasCoords: LayoutCoordinates? = null

    var version by mutableIntStateOf(0)
        private set

    fun setCanvasCoordinates(coords: LayoutCoordinates) {
        canvasCoords = coords
    }

    /**
     * Returns [childCoords]' unclipped bounding box in canvas-local space, invariant under scrolling.
     */
    fun localRectOf(childCoords: LayoutCoordinates): Rect? {
        val canvas = canvasCoords ?: return null
        if (!canvas.isAttached || !childCoords.isAttached) return null
        return canvas.localBoundingBoxOf(childCoords, clipBounds = false)
    }

    /**
     * Converts a point expressed in [sourceCoords] (e.g. [FormulaViewport]) into canvas-local space.
     */
    fun canvasLocalPoint(sourceCoords: LayoutCoordinates, pointInSource: Offset): Offset? {
        val canvas = canvasCoords ?: return null
        if (!canvas.isAttached || !sourceCoords.isAttached) return null
        return canvas.localPositionOf(sourceCoords, pointInSource)
    }

    fun allAnchors(): List<CaretAnchor> {
        @Suppress("UNUSED_EXPRESSION")
        version
        return anchorsByPath.values.flatten()
    }

    fun anchorFor(cursor: Cursor): CaretAnchor? {
        @Suppress("UNUSED_EXPRESSION")
        version
        val list = anchorsByPath[cursor.path] ?: return null
        val direct = list.getOrNull(cursor.index)
        if (direct != null && direct.index == cursor.index) return direct
        return list.firstOrNull { it.index == cursor.index }
    }

    fun caretRectFor(cursor: Cursor): Rect? = anchorFor(cursor)?.toRect()

    /**
     * Returns the canvas-local bounding rectangle spanning an active non-empty [range],
     * used to position selection handles, hit-test drag-and-drop starts, and anchor the floating bar.
     */
    fun selectionBoundsFor(range: NormalizedRange): Rect? {
        if (range.isEmpty) return null
        @Suppress("UNUSED_EXPRESSION")
        version
        val list = anchorsByPath[range.path] ?: return null
        val startA = list.firstOrNull { it.index == range.start }
            ?: list.lastOrNull { it.index <= range.start }
            ?: return null
        val endA = list.firstOrNull { it.index == range.end }
            ?: list.firstOrNull { it.index >= range.end }
            ?: return null
        val left = minOf(startA.x, endA.x)
        val right = maxOf(startA.x, endA.x)
        val top = minOf(startA.yTop, endA.yTop)
        val bottom = maxOf(startA.yBottom, endA.yBottom)
        return Rect(left, top, right, bottom)
    }

    fun slotBoundsFor(path: SlotPath): SlotBounds? {
        @Suppress("UNUSED_EXPRESSION")
        version
        return slotsByPath[path]
    }

    fun registerSlot(bounds: SlotBounds) {
        val prev = slotsByPath[bounds.path]
        if (prev != null && prev.matchesApprox(bounds)) return
        slotsByPath[bounds.path] = bounds
        version++
    }

    /**
     * Registers an optional broader structural hit zone (e.g. full fraction-bar width for a narrow numerator).
     */
    fun registerSlotHitArea(path: SlotPath, hitRect: Rect) {
        val prev = hitAreasByPath[path]
        if (prev != null && rectMatchesApprox(prev, hitRect)) return
        hitAreasByPath[path] = hitRect
        version++
    }

    fun registerRowCarets(path: SlotPath, anchors: List<CaretAnchor>) {
        val prev = anchorsByPath[path]
        if (prev != null && anchorsMatchApprox(prev, anchors)) return
        anchorsByPath[path] = anchors
        version++
    }

    /**
     * Removes any slots, hit areas, or anchors that no longer exist in [root] after an AST mutation.
     */
    fun pruneInvalid(root: RowNode) {
        var changed = false
        val slotIter = slotsByPath.entries.iterator()
        while (slotIter.hasNext()) {
            val entry = slotIter.next()
            val row = TreeOps.rowAt(root, entry.key)
            if (row == null || row.isEmpty != entry.value.isEmpty) {
                slotIter.remove()
                changed = true
            }
        }
        val hitIter = hitAreasByPath.entries.iterator()
        while (hitIter.hasNext()) {
            if (TreeOps.rowAt(root, hitIter.next().key) == null) {
                hitIter.remove()
                changed = true
            }
        }
        val anchorIter = anchorsByPath.entries.iterator()
        while (anchorIter.hasNext()) {
            val entry = anchorIter.next()
            val row = TreeOps.rowAt(root, entry.key)
            if (row == null || entry.value.size != RowAnalyzer.analyze(row).validAnchorCount(row.size)) {
                anchorIter.remove()
                changed = true
            }
        }
        if (changed) version++
    }

    /**
     * Resolves a canvas-local tap [point] to the nearest valid [Cursor]:
     * 1. Finds the deepest slot whose effective bounds (union of its exact inclusive rect and any
     *    disjoint structural hit area, currently only fraction numerator/denominator bar bands)
     *    contain [point].
     *    - If it has no registered descendant anchor lists, chooses the horizontally closest anchor
     *      inside that slot so sibling slots never steal an exact hit.
     *    - If it has registered descendant anchor lists (tap fell in container whitespace), runs weighted
     *      Voronoi (`dx² + (2·dy)²`, i.e., 2× vertical distance weight / 4× squared vertical penalty)
     *      over the container and its descendants so every boundary anchor hits itself and whitespace
     *      near scripts resolves intuitively.
     * 2. Outside all effective slot rects (viewport margins), runs the same weighted Voronoi across all anchors.
     */
    fun hitTest(point: Offset): Cursor? {
        if (anchorsByPath.isEmpty()) return null

        val exactWinner = slotsByPath.values
            .filter { containsInclusive(effectiveRect(it), point) }
            .minWithOrNull(
                compareByDescending<SlotBounds> { it.depth }
                    .thenBy { rectArea(effectiveRect(it)) }
                    .thenBy { distSquared(point, effectiveRect(it).center) },
            )

        if (exactWinner != null) {
            val descendants = anchorsByPath.entries.filter { (path, _) ->
                exactWinner.path.isStrictAncestorOf(path)
            }
            if (descendants.isEmpty()) {
                val best = anchorsByPath[exactWinner.path]?.minWithOrNull(
                    compareBy<CaretAnchor> { abs(point.x - it.x) }
                        .thenBy { verticalGap(point.y, it.yTop, it.yBottom) },
                )
                if (best != null) return Cursor(best.path, best.index)
            } else {
                val candidates = buildList {
                    anchorsByPath[exactWinner.path]?.let(::addAll)
                    for ((_, list) in descendants) addAll(list)
                }
                return nearestWeightedAnchor(point, candidates)
            }
        }

        return nearestWeightedAnchor(point, anchorsByPath.values.flatten())
    }

    private fun effectiveRect(slot: SlotBounds): Rect {
        val hitArea = hitAreasByPath[slot.path] ?: return slot.rect
        return Rect(
            left = minOf(slot.rect.left, hitArea.left),
            top = minOf(slot.rect.top, hitArea.top),
            right = maxOf(slot.rect.right, hitArea.right),
            bottom = maxOf(slot.rect.bottom, hitArea.bottom),
        )
    }

    private fun nearestWeightedAnchor(point: Offset, candidates: List<CaretAnchor>): Cursor? {
        val best = candidates.minWithOrNull(
            compareBy<CaretAnchor> { weightedDistSq(point, it) }
                .thenBy { it.path.steps.size }
                .thenBy { abs(point.x - it.x) },
        ) ?: return null
        return Cursor(best.path, best.index)
    }

    private fun weightedDistSq(point: Offset, anchor: CaretAnchor): Float {
        val dx = point.x - anchor.x
        val dy = verticalGap(point.y, anchor.yTop, anchor.yBottom) * 2f
        return dx * dx + dy * dy
    }
}

private fun SlotPath.isStrictAncestorOf(other: SlotPath): Boolean {
    if (other.steps.size <= steps.size) return false
    for (i in steps.indices) {
        if (other.steps[i] != steps[i]) return false
    }
    return true
}

private fun containsInclusive(rect: Rect, point: Offset, eps: Float = 0.5f): Boolean =
    point.x >= rect.left - eps &&
        point.x <= rect.right + eps &&
        point.y >= rect.top - eps &&
        point.y <= rect.bottom + eps

private fun rectArea(rect: Rect): Float =
    rect.width.coerceAtLeast(0f) * rect.height.coerceAtLeast(0f)

private fun verticalGap(y: Float, yTop: Float, yBottom: Float): Float = when {
    y < yTop -> yTop - y
    y > yBottom -> y - yBottom
    else -> 0f
}

private fun distSquared(a: Offset, b: Offset): Float {
    val dx = a.x - b.x
    val dy = a.y - b.y
    return dx * dx + dy * dy
}

internal fun rectMatchesApprox(a: Rect, b: Rect, eps: Float = 0.5f): Boolean =
    abs(a.left - b.left) <= eps &&
        abs(a.top - b.top) <= eps &&
        abs(a.right - b.right) <= eps &&
        abs(a.bottom - b.bottom) <= eps

private fun anchorsMatchApprox(a: List<CaretAnchor>, b: List<CaretAnchor>): Boolean {
    if (a.size != b.size) return false
    for (i in a.indices) {
        if (!a[i].matchesApprox(b[i])) return false
    }
    return true
}
