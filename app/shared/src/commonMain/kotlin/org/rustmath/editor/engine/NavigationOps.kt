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
            return Cursor(cursor.path, cursor.index - 1)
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
        return Cursor(parentPath, step.nodeIndex)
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
            return Cursor(cursor.path, cursor.index + 1)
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
        return Cursor(parentPath, step.nodeIndex + 1)
    }

    /**
     * True 2D upward spatial navigation:
     * - Adjacent `Sup` -> enters superscript slot directly.
     * - Inside `Sub` -> exits upward back to base row.
     * - Fraction denominator -> numerator (descending into bottom floor of nested fraction).
     * - Root radicand -> active degree; Integral lower -> upper; Binom n -> k.
     * - System row[i] -> row[i - 1]; Matrix (r, c) -> (r - 1, c).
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
                return Cursor(parentPath, step.nodeIndex)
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
     * True 2D downward spatial navigation:
     * - Adjacent `Sub` -> enters subscript slot directly.
     * - Inside `Sup` -> exits downward back to base row right before `Sup`.
     * - Fraction numerator -> denominator; Root degree -> radicand; Integral upper -> lower.
     * - Binom k -> n; System row[i] -> row[i + 1]; Matrix (r, c) -> (r + 1, c).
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
                return Cursor(parentPath, step.nodeIndex)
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
     * Jumps to the next empty placeholder or missing-base position in document order,
     * or exits the current construct if none remain.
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
            Cursor(parentPath, step.nodeIndex + 1)
        }
    }

    private fun enterAdjacentSup(row: RowNode, cursor: Cursor): Cursor? {
        val right = row.children.getOrNull(cursor.index)
        if (right is MathNode.Sup) {
            return Cursor(cursor.path.child(cursor.index, 0), right.exp.size)
        }
        if (cursor.index > 0) {
            val left = row.children[cursor.index - 1]
            if (left is MathNode.Sup) {
                return Cursor(cursor.path.child(cursor.index - 1, 0), left.exp.size)
            }
        }
        return null
    }

    private fun enterAdjacentSub(row: RowNode, cursor: Cursor): Cursor? {
        val right = row.children.getOrNull(cursor.index)
        if (right is MathNode.Sub) {
            return Cursor(cursor.path.child(cursor.index, 0), right.sub.size)
        }
        if (cursor.index > 0) {
            val left = row.children[cursor.index - 1]
            if (left is MathNode.Sub) {
                return Cursor(cursor.path.child(cursor.index - 1, 0), left.sub.size)
            }
        }
        return null
    }

    private fun upwardSlot(node: MathNode, slotIndex: Int): Int? = when (node) {
        is MathNode.Fraction -> if (slotIndex == 1) 0 else null
        is MathNode.Root -> if (slotIndex == 1 && node.degree != null) 0 else null
        is MathNode.SystemNode -> if (slotIndex > 0) slotIndex - 1 else null
        is MathNode.IntegralNode -> if (node.isDefinite && slotIndex == 0) 1 else null
        is MathNode.Binom -> if (slotIndex == 0) 1 else null
        is MathNode.MatrixNode -> if (node.rowOf(slotIndex) > 0) slotIndex - node.colCount else null
        else -> null
    }

    private fun downwardSlot(node: MathNode, slotIndex: Int): Int? = when (node) {
        is MathNode.Fraction -> if (slotIndex == 0) 1 else null
        is MathNode.Root -> if (slotIndex == 0) 1 else null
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
            if (diag.reason == IncompleteReason.MISSING_BASE || diag.reason == IncompleteReason.EMPTY_GROUP) {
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
