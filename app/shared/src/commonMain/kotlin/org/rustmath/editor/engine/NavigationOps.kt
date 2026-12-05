package org.rustmath.editor.engine

import org.rustmath.editor.model.Cursor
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
            if (prevNode.slotCount > 0) {
                val lastSlotIdx = prevNode.slotCount - 1
                val lastSlot = prevNode.slotAt(lastSlotIdx)
                return Cursor(cursor.path.child(cursor.index - 1, lastSlotIdx), lastSlot.size)
            }
            return Cursor(cursor.path, cursor.index - 1)
        }

        // At start of current slot -> step to previous slot of parent node or exit before parent node
        val step = cursor.path.lastStep() ?: return cursor
        val parentPath = cursor.path.parent() ?: return cursor
        val parentRow = TreeOps.rowAt(root, parentPath) ?: return cursor
        val parentNode = parentRow.children.getOrNull(step.nodeIndex) ?: return cursor

        if (step.slotIndex > 0) {
            val prevSlotIdx = step.slotIndex - 1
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
            if (nextNode.slotCount > 0) {
                return Cursor(cursor.path.child(cursor.index, 0), 0)
            }
            return Cursor(cursor.path, cursor.index + 1)
        }

        // At end of current slot -> step to next slot of parent node or exit after parent node
        val step = cursor.path.lastStep() ?: return cursor
        val parentPath = cursor.path.parent() ?: return cursor
        val parentRow = TreeOps.rowAt(root, parentPath) ?: return cursor
        val parentNode = parentRow.children.getOrNull(step.nodeIndex) ?: return cursor

        if (step.slotIndex + 1 < parentNode.slotCount) {
            val nextSlotIdx = step.slotIndex + 1
            return Cursor(parentPath.child(step.nodeIndex, nextSlotIdx), 0)
        }
        return Cursor(parentPath, step.nodeIndex + 1)
    }

    /**
     * True 2D upward spatial navigation:
     * - Fraction denominator -> numerator (descending into bottom floor of nested fraction if numerator is a single fraction).
     * - Power base -> exponent.
     * - NthRoot radicand -> degree.
     * - System row[i] -> row[i - 1].
     * - Walks up enclosing ancestors if current slot has no direct upward neighbor.
     */
    fun moveUp(root: RowNode, rawCursor: Cursor): Cursor {
        val cursor = TreeOps.clampCursor(root, rawCursor)
        val currentRow = TreeOps.rowAt(root, cursor.path) ?: return cursor
        val ratio = if (currentRow.isEmpty) 1.0 else cursor.index.toDouble() / currentRow.size.toDouble()

        var walkPath = cursor.path
        while (!walkPath.isRoot) {
            val step = walkPath.lastStep() ?: break
            val parentPath = walkPath.parent() ?: break
            val parentRow = TreeOps.rowAt(root, parentPath) ?: break
            val parentNode = parentRow.children.getOrNull(step.nodeIndex) ?: break

            val targetSlotIdx = upwardSlot(parentNode, step.slotIndex)
            if (targetSlotIdx != null) {
                val targetPath = parentPath.child(step.nodeIndex, targetSlotIdx)
                val targetRow = parentNode.slotAt(targetSlotIdx)
                // Multi-story fraction elevator: if jumping up into a slot whose sole child is a Fraction,
                // land directly in its lower floor (denominator) so another Up climbs to the top floor!
                if (parentNode is MathNode.Fraction && targetRow.size == 1 && targetRow.children[0] is MathNode.Fraction) {
                    val innerFrac = targetRow.children[0] as MathNode.Fraction
                    val innerDenPath = targetPath.child(0, 1)
                    val idx = scaledIndex(innerFrac.den.size, ratio)
                    return Cursor(innerDenPath, idx)
                }
                return Cursor(targetPath, scaledIndex(targetRow.size, ratio))
            }
            walkPath = parentPath
        }
        return cursor
    }

    /**
     * True 2D downward spatial navigation:
     * - Fraction numerator -> denominator (climbing cleanly through multi-story fractions).
     * - Power exponent -> base.
     * - NthRoot degree -> radicand.
     * - System row[i] -> row[i + 1].
     */
    fun moveDown(root: RowNode, rawCursor: Cursor): Cursor {
        val cursor = TreeOps.clampCursor(root, rawCursor)
        val currentRow = TreeOps.rowAt(root, cursor.path) ?: return cursor
        val ratio = if (currentRow.isEmpty) 1.0 else cursor.index.toDouble() / currentRow.size.toDouble()

        var walkPath = cursor.path
        while (!walkPath.isRoot) {
            val step = walkPath.lastStep() ?: break
            val parentPath = walkPath.parent() ?: break
            val parentRow = TreeOps.rowAt(root, parentPath) ?: break
            val parentNode = parentRow.children.getOrNull(step.nodeIndex) ?: break

            val targetSlotIdx = downwardSlot(parentNode, step.slotIndex)
            if (targetSlotIdx != null) {
                val targetPath = parentPath.child(step.nodeIndex, targetSlotIdx)
                val targetRow = parentNode.slotAt(targetSlotIdx)
                if (parentNode is MathNode.Fraction && targetRow.size == 1 && targetRow.children[0] is MathNode.Fraction) {
                    val innerFrac = targetRow.children[0] as MathNode.Fraction
                    val innerNumPath = targetPath.child(0, 0)
                    val idx = scaledIndex(innerFrac.num.size, ratio)
                    return Cursor(innerNumPath, idx)
                }
                return Cursor(targetPath, scaledIndex(targetRow.size, ratio))
            }
            walkPath = parentPath
        }
        return cursor
    }

    /**
     * Jumps to the next empty placeholder slot in document order, or exits the current construct if none remain.
     */
    fun jumpNextSlot(root: RowNode, rawCursor: Cursor): Cursor {
        val cursor = TreeOps.clampCursor(root, rawCursor)
        val allEmpty = collectEmptySlots(root, SlotPath())
        if (allEmpty.isNotEmpty()) {
            val afterCurrent = allEmpty.firstOrNull { comparePaths(it, cursor.path) > 0 }
            val chosen = afterCurrent ?: allEmpty.firstOrNull { it != cursor.path }
            if (chosen != null) return Cursor(chosen, 0)
        }
        // Otherwise advance out of current slot to next sibling slot or parent end
        val step = cursor.path.lastStep() ?: return Cursor(SlotPath(), root.size)
        val parentPath = cursor.path.parent() ?: return Cursor(SlotPath(), root.size)
        val parentRow = TreeOps.rowAt(root, parentPath) ?: return cursor
        val parentNode = parentRow.children.getOrNull(step.nodeIndex) ?: return cursor
        return if (step.slotIndex + 1 < parentNode.slotCount) {
            Cursor(parentPath.child(step.nodeIndex, step.slotIndex + 1), 0)
        } else {
            Cursor(parentPath, step.nodeIndex + 1)
        }
    }

    private fun upwardSlot(node: MathNode, slotIndex: Int): Int? = when (node) {
        is MathNode.Fraction -> if (slotIndex == 1) 0 else null
        is MathNode.Power -> if (slotIndex == 0) 1 else null
        is MathNode.NthRoot -> if (slotIndex == 1) 0 else null
        is MathNode.SystemNode -> if (slotIndex > 0) slotIndex - 1 else null
        is MathNode.IntegralNode -> if (node.isDefinite && slotIndex == 0) 1 else null
        else -> null
    }

    private fun downwardSlot(node: MathNode, slotIndex: Int): Int? = when (node) {
        is MathNode.Fraction -> if (slotIndex == 0) 1 else null
        is MathNode.Power -> if (slotIndex == 1) 0 else null
        is MathNode.NthRoot -> if (slotIndex == 0) 1 else null
        is MathNode.SystemNode -> if (slotIndex + 1 < node.rows.size) slotIndex + 1 else null
        is MathNode.IntegralNode -> if (node.isDefinite && slotIndex == 1) 0 else null
        else -> null
    }

    private fun scaledIndex(size: Int, ratio: Double): Int =
        if (size == 0) 0 else (ratio * size).toInt().coerceIn(0, size)

    private fun collectEmptySlots(row: RowNode, path: SlotPath): List<SlotPath> {
        if (row.isEmpty) return listOf(path)
        val out = mutableListOf<SlotPath>()
        for ((i, child) in row.children.withIndex()) {
            for (s in 0 until child.slotCount) {
                out.addAll(collectEmptySlots(child.slotAt(s), path.child(i, s)))
            }
        }
        return out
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
