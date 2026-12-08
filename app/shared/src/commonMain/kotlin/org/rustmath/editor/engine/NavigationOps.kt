package org.rustmath.editor.engine

import org.rustmath.editor.analysis.RowAnalyzer
import org.rustmath.editor.model.Cursor
import org.rustmath.editor.model.IncompleteReason
import org.rustmath.editor.model.MathNode
import org.rustmath.editor.model.RowNode
import org.rustmath.editor.model.SlotPath
import org.rustmath.editor.model.TreeOps

object NavigationOps {
    fun moveLeft(root: RowNode, rawCursor: Cursor): Cursor {
        val cursor = TreeOps.clampCursor(root, rawCursor)
        val row = TreeOps.rowAt(root, cursor.path) ?: return cursor

        if (cursor.index > 0) {
            val prevNode = row.children[cursor.index - 1]
            val active = prevNode.activeSlotIndices()
            if (active.isNotEmpty()) {
                val lastSlotIdx = active.last()
                val lastSlot = prevNode.slotAt(lastSlotIdx)
                return Cursor(cursor.path.child(cursor.index - 1, lastSlotIdx), lastSlot.size)
            }
            return skipForbiddenLeft(row, cursor.path, cursor.index - 1)
        }

        val step = cursor.path.lastStep() ?: return cursor
        val parentPath = cursor.path.parent() ?: return cursor
        val parentRow = TreeOps.rowAt(root, parentPath) ?: return cursor
        val parentNode = parentRow.children.getOrNull(step.nodeIndex) ?: return cursor

        val active = parentNode.activeSlotIndices()
        val pos = active.indexOf(step.slotIndex)
        if (pos > 0) {
            val prevSlotIdx = active[pos - 1]
            val prevSlot = parentNode.slotAt(prevSlotIdx)
            return Cursor(parentPath.child(step.nodeIndex, prevSlotIdx), prevSlot.size)
        }
        return skipForbiddenLeft(parentRow, parentPath, step.nodeIndex)
    }

    fun moveRight(root: RowNode, rawCursor: Cursor): Cursor {
        val cursor = TreeOps.clampCursor(root, rawCursor)
        val row = TreeOps.rowAt(root, cursor.path) ?: return cursor

        if (cursor.index < row.size) {
            val nextNode = row.children[cursor.index]
            val active = nextNode.activeSlotIndices()
            if (active.isNotEmpty()) {
                return Cursor(cursor.path.child(cursor.index, active.first()), 0)
            }
            return skipForbiddenRight(row, cursor.path, cursor.index + 1)
        }

        val step = cursor.path.lastStep() ?: return cursor
        val parentPath = cursor.path.parent() ?: return cursor
        val parentRow = TreeOps.rowAt(root, parentPath) ?: return cursor
        val parentNode = parentRow.children.getOrNull(step.nodeIndex) ?: return cursor

        val active = parentNode.activeSlotIndices()
        val pos = active.indexOf(step.slotIndex)
        if (pos >= 0 && pos + 1 < active.size) {
            val nextSlotIdx = active[pos + 1]
            return Cursor(parentPath.child(step.nodeIndex, nextSlotIdx), 0)
        }
        return skipForbiddenRight(parentRow, parentPath, step.nodeIndex + 1)
    }

    /**
     * Returns true when [cursor] stands directly at the ghost `)` boundary of a non-empty
     * unclosed `(` group, so pressing `→` should solidify the ghost `)` and exit the group.
     */
    fun shouldMaterializeGhostCloseOnRight(root: RowNode, rawCursor: Cursor): Boolean {
        val cursor = TreeOps.clampCursor(root, rawCursor)
        val row = TreeOps.rowAt(root, cursor.path) ?: return false
        val analysis = RowAnalyzer.analyze(row)
        val seg = analysis.segmentForCursor(cursor.index) ?: return false
        if (cursor.index != seg.end) return false
        val innermost = analysis.ghostClosesAt[seg.end]?.firstOrNull() ?: return false
        return !innermost.isEmptyGroup
    }

    /**
     * True 2D upward spatial navigation across fractions, scripts, roots, calculus heads,
     * combinatorics, systems, and matrices.
     */
    fun moveUp(root: RowNode, rawCursor: Cursor): Cursor {
        val cursor = TreeOps.clampCursor(root, rawCursor)
        val currentRow = TreeOps.rowAt(root, cursor.path) ?: return cursor
        val ratio = if (currentRow.isEmpty) 1.0 else cursor.index.toDouble() / currentRow.size.toDouble()

        enterAdjacentSup(currentRow, cursor)?.let { return it }

        var walkPath = cursor.path
        while (!walkPath.isRoot) {
            val step = walkPath.lastStep() ?: break
            val parentPath = walkPath.parent() ?: break
            val parentRow = TreeOps.rowAt(root, parentPath) ?: break
            val parentNode = parentRow.children.getOrNull(step.nodeIndex) ?: break

            if (parentNode is MathNode.Sub) {
                return skipForbiddenLeft(parentRow, parentPath, step.nodeIndex)
            }
            val targetSlotIdx = upwardSlot(parentNode, step.slotIndex)
            if (targetSlotIdx != null && parentNode.hasSlot(targetSlotIdx)) {
                val targetPath = parentPath.child(step.nodeIndex, targetSlotIdx)
                val targetRow = parentNode.slotAt(targetSlotIdx)
                if (parentNode is MathNode.Fraction && targetRow.size == 1 && targetRow.children[0] is MathNode.Fraction) {
                    val innerFrac = targetRow.children[0] as MathNode.Fraction
                    return Cursor(targetPath.child(0, 1), scaledIndex(innerFrac.den.size, ratio))
                }
                return Cursor(targetPath, scaledIndex(targetRow.size, ratio))
            }
            walkPath = parentPath
        }
        return cursor
    }

    /**
     * True 2D downward spatial navigation across fractions, scripts, roots, calculus heads,
     * combinatorics, systems, and matrices.
     */
    fun moveDown(root: RowNode, rawCursor: Cursor): Cursor {
        val cursor = TreeOps.clampCursor(root, rawCursor)
        val currentRow = TreeOps.rowAt(root, cursor.path) ?: return cursor
        val ratio = if (currentRow.isEmpty) 1.0 else cursor.index.toDouble() / currentRow.size.toDouble()

        enterAdjacentSub(currentRow, cursor)?.let { return it }

        var walkPath = cursor.path
        while (!walkPath.isRoot) {
            val step = walkPath.lastStep() ?: break
            val parentPath = walkPath.parent() ?: break
            val parentRow = TreeOps.rowAt(root, parentPath) ?: break
            val parentNode = parentRow.children.getOrNull(step.nodeIndex) ?: break

            if (parentNode is MathNode.Sup) {
                return skipForbiddenLeft(parentRow, parentPath, step.nodeIndex)
            }
            val targetSlotIdx = downwardSlot(parentNode, step.slotIndex)
            if (targetSlotIdx != null && parentNode.hasSlot(targetSlotIdx)) {
                val targetPath = parentPath.child(step.nodeIndex, targetSlotIdx)
                val targetRow = parentNode.slotAt(targetSlotIdx)
                if (parentNode is MathNode.Fraction && targetRow.size == 1 && targetRow.children[0] is MathNode.Fraction) {
                    val innerFrac = targetRow.children[0] as MathNode.Fraction
                    return Cursor(targetPath.child(0, 0), scaledIndex(innerFrac.num.size, ratio))
                }
                return Cursor(targetPath, scaledIndex(targetRow.size, ratio))
            }
            walkPath = parentPath
        }
        return cursor
    }

    /**
     * Jumps to the next empty placeholder, missing base, empty group, or missing function argument
     * in document order, or exits the current construct if none remain.
     */
    fun jumpNextSlot(root: RowNode, rawCursor: Cursor): Cursor {
        val cursor = TreeOps.clampCursor(root, rawCursor)
        val targets = collectEmptyTargets(root, SlotPath())
        if (targets.isNotEmpty()) {
            val afterCurrent = targets.firstOrNull { compareCursors(it, cursor) > 0 }
            val chosen = afterCurrent ?: targets.firstOrNull { it != cursor }
            if (chosen != null) return chosen
        }
        val step = cursor.path.lastStep() ?: return Cursor(SlotPath(), root.size)
        val parentPath = cursor.path.parent() ?: return Cursor(SlotPath(), root.size)
        val parentRow = TreeOps.rowAt(root, parentPath) ?: return cursor
        val parentNode = parentRow.children.getOrNull(step.nodeIndex) ?: return cursor
        val active = parentNode.activeSlotIndices()
        val pos = active.indexOf(step.slotIndex)
        return if (pos >= 0 && pos + 1 < active.size) {
            Cursor(parentPath.child(step.nodeIndex, active[pos + 1]), 0)
        } else {
            skipForbiddenRight(parentRow, parentPath, step.nodeIndex + 1)
        }
    }

    internal fun skipForbiddenRight(row: RowNode, path: SlotPath, startIdx: Int): Cursor {
        val forbidden = RowAnalyzer.analyze(row).forbiddenCaretIndices
        var idx = startIdx
        while (idx in forbidden && idx < row.size) {
            val next = row.children[idx]
            val active = next.activeSlotIndices()
            if (active.isNotEmpty()) {
                return Cursor(path.child(idx, active.first()), 0)
            }
            idx++
        }
        return Cursor(path, idx)
    }

    private fun skipForbiddenLeft(row: RowNode, path: SlotPath, startIdx: Int): Cursor {
        val forbidden = RowAnalyzer.analyze(row).forbiddenCaretIndices
        var idx = startIdx
        while (idx in forbidden && idx > 0) {
            val prev = row.children[idx - 1]
            val active = prev.activeSlotIndices()
            if (active.isNotEmpty()) {
                val lastSlot = active.last()
                return Cursor(path.child(idx - 1, lastSlot), prev.slotAt(lastSlot).size)
            }
            idx--
        }
        return Cursor(path, idx)
    }

    private fun enterAdjacentSup(row: RowNode, cursor: Cursor): Cursor? {
        val right = row.children.getOrNull(cursor.index)
        if (right is MathNode.Sup) return Cursor(cursor.path.child(cursor.index, 0), right.exp.size)
        if (cursor.index > 0) {
            val left = row.children[cursor.index - 1]
            if (left is MathNode.Sup) return Cursor(cursor.path.child(cursor.index - 1, 0), left.exp.size)
        }
        return null
    }

    private fun enterAdjacentSub(row: RowNode, cursor: Cursor): Cursor? {
        val right = row.children.getOrNull(cursor.index)
        if (right is MathNode.Sub) return Cursor(cursor.path.child(cursor.index, 0), right.sub.size)
        if (cursor.index > 0) {
            val left = row.children[cursor.index - 1]
            if (left is MathNode.Sub) return Cursor(cursor.path.child(cursor.index - 1, 0), left.sub.size)
        }
        return null
    }

    private fun upwardSlot(node: MathNode, slotIndex: Int): Int? = when (node) {
        is MathNode.Fraction -> if (slotIndex == 1) 0 else null
        is MathNode.MixedFraction -> if (slotIndex == 2) 1 else null
        is MathNode.Root -> if (slotIndex == 1 && node.degree != null) 0 else null
        is MathNode.DerivHead -> if (slotIndex == 1 && node.order != null) 0 else null
        is MathNode.SigmaHead -> if (slotIndex == 0 || slotIndex == 1) 2 else null
        is MathNode.SystemNode -> if (slotIndex > 0) slotIndex - 1 else null
        is MathNode.IntegralNode -> if (node.isDefinite && slotIndex == 0) 1 else null
        is MathNode.Binom -> if (slotIndex == 0) 1 else null
        is MathNode.MatrixNode -> if (node.rowOf(slotIndex) > 0) slotIndex - node.colCount else null
        else -> null
    }

    private fun downwardSlot(node: MathNode, slotIndex: Int): Int? = when (node) {
        is MathNode.Fraction -> if (slotIndex == 0) 1 else null
        is MathNode.MixedFraction -> if (slotIndex == 1) 2 else null
        is MathNode.Root -> if (slotIndex == 0) 1 else null
        is MathNode.DerivHead -> if (slotIndex == 0) 1 else null
        is MathNode.SigmaHead -> if (slotIndex == 2) 1 else null
        is MathNode.SystemNode -> if (slotIndex + 1 < node.rows.size) slotIndex + 1 else null
        is MathNode.IntegralNode -> if (node.isDefinite && slotIndex == 1) 0 else null
        is MathNode.Binom -> if (slotIndex == 1) 0 else null
        is MathNode.MatrixNode -> if (node.rowOf(slotIndex) + 1 < node.rowCount) slotIndex + node.colCount else null
        else -> null
    }

    private fun scaledIndex(size: Int, ratio: Double): Int =
        if (size == 0) 0 else (ratio * size).toInt().coerceIn(0, size)

    private fun collectEmptyTargets(row: RowNode, path: SlotPath): List<Cursor> {
        if (row.isEmpty) return listOf(Cursor(path, 0))
        val out = mutableListOf<Cursor>()
        val analysis = RowAnalyzer.analyze(row)
        for (diag in analysis.diagnostics) {
            if (diag.reason == IncompleteReason.MISSING_BASE ||
                diag.reason == IncompleteReason.EMPTY_GROUP ||
                diag.reason == IncompleteReason.FUNC_NO_ARG
            ) {
                out.add(Cursor(path, diag.index))
            }
        }
        for ((i, child) in row.children.withIndex()) {
            for (s in child.activeSlotIndices()) {
                out.addAll(collectEmptyTargets(child.slotAt(s), path.child(i, s)))
            }
        }
        return out
    }

    private fun compareCursors(a: Cursor, b: Cursor): Int {
        val pathCmp = comparePaths(a.path, b.path)
        return if (pathCmp != 0) pathCmp else a.index.compareTo(b.index)
    }

    private fun comparePaths(a: SlotPath, b: SlotPath): Int {
        val minLen = minOf(a.steps.size, b.steps.size)
        for (i in 0 until minLen) {
            val sa = a.steps[i]
            val sb = b.steps[i]
            if (sa.nodeIndex != sb.nodeIndex) return sa.nodeIndex.compareTo(sb.nodeIndex)
            if (sa.slotIndex != sb.slotIndex) return sa.slotIndex.compareTo(sb.slotIndex)
        }
        return a.steps.size.compareTo(b.steps.size)
    }
}
