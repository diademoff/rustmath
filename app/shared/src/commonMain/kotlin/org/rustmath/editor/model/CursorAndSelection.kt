package org.rustmath.editor.model

import kotlinx.serialization.Serializable

@Serializable
data class SlotStep(
    val nodeIndex: Int,
    val slotIndex: Int,
)

@Serializable
data class SlotPath(
    val steps: List<SlotStep> = emptyList(),
) {
    val isRoot: Boolean get() = steps.isEmpty()
    val depth: Int get() = steps.size

    fun child(nodeIndex: Int, slotIndex: Int): SlotPath =
        SlotPath(steps + SlotStep(nodeIndex, slotIndex))

    fun parent(): SlotPath? =
        if (steps.isEmpty()) null else SlotPath(steps.dropLast(1))

    fun lastStep(): SlotStep? = steps.lastOrNull()

    fun isPrefixOf(other: SlotPath): Boolean {
        if (other.steps.size < steps.size) return false
        for (i in steps.indices) {
            if (other.steps[i] != steps[i]) return false
        }
        return true
    }
}

@Serializable
data class Cursor(
    val path: SlotPath = SlotPath(),
    val index: Int = 0,
)

@Serializable
data class Selection(
    val anchor: Cursor = Cursor(),
    val focus: Cursor = Cursor(),
) {
    val isCollapsed: Boolean get() = anchor == focus

    companion object {
        fun collapsed(cursor: Cursor): Selection = Selection(cursor, cursor)
        fun collapsed(path: SlotPath, index: Int): Selection = collapsed(Cursor(path, index))
        fun range(path: SlotPath, start: Int, end: Int): Selection =
            Selection(Cursor(path, start), Cursor(path, end))
    }
}

data class NormalizedRange(
    val path: SlotPath,
    val start: Int,
    val end: Int,
) {
    val isEmpty: Boolean get() = start == end
    val length: Int get() = end - start
}

object TreeOps {
    fun rowAt(root: RowNode, path: SlotPath): RowNode? {
        var current = root
        for (step in path.steps) {
            val child = current.children.getOrNull(step.nodeIndex) ?: return null
            if (!child.hasSlot(step.slotIndex)) return null
            current = child.slotAt(step.slotIndex)
        }
        return current
    }

    fun parentNodeAt(root: RowNode, path: SlotPath): Pair<MathNode, SlotStep>? {
        val last = path.lastStep() ?: return null
        val parentRow = rowAt(root, path.parent() ?: return null) ?: return null
        val node = parentRow.children.getOrNull(last.nodeIndex) ?: return null
        return node to last
    }

    fun replaceRow(root: RowNode, path: SlotPath, transform: (RowNode) -> RowNode): RowNode {
        if (path.steps.isEmpty()) return transform(root)
        return replaceRowRecursive(root, path.steps, 0, transform)
    }

    private fun replaceRowRecursive(
        row: RowNode,
        steps: List<SlotStep>,
        depth: Int,
        transform: (RowNode) -> RowNode,
    ): RowNode {
        val step = steps[depth]
        val child = row.children[step.nodeIndex]
        val oldSlot = child.slotAt(step.slotIndex)
        val newSlot = if (depth == steps.lastIndex) {
            transform(oldSlot)
        } else {
            replaceRowRecursive(oldSlot, steps, depth + 1, transform)
        }
        val updatedChild = child.withSlot(step.slotIndex, newSlot)
        val updatedChildren = row.children.toMutableList()
        updatedChildren[step.nodeIndex] = updatedChild
        return RowNode(updatedChildren.toList())
    }

    fun clampCursor(root: RowNode, cursor: Cursor): Cursor {
        var validSteps = cursor.path.steps
        while (validSteps.isNotEmpty() && rowAt(root, SlotPath(validSteps)) == null) {
            validSteps = validSteps.dropLast(1)
        }
        val path = SlotPath(validSteps)
        val row = rowAt(root, path) ?: root
        val idx = cursor.index.coerceIn(0, row.size)
        return Cursor(path, idx)
    }

    /**
     * Normalizes an arbitrary selection into a contiguous `[start, end)` range inside a single [RowNode].
     * When `anchor` and `focus` live in different slots, lifts both endpoints to their Lowest Common Ancestor.
     */
    fun normalizeSelection(root: RowNode, selection: Selection): NormalizedRange {
        val a = clampCursor(root, selection.anchor)
        val b = clampCursor(root, selection.focus)
        if (a.path == b.path) {
            return NormalizedRange(a.path, minOf(a.index, b.index), maxOf(a.index, b.index))
        }

        val stepsA = a.path.steps
        val stepsB = b.path.steps
        var common = 0
        while (common < stepsA.size && common < stepsB.size && stepsA[common] == stepsB[common]) {
            common++
        }
        val lcaPath = SlotPath(stepsA.take(common))
        val row = rowAt(root, lcaPath) ?: root

        val idxA = if (common < stepsA.size) stepsA[common].nodeIndex else a.index
        val idxB = if (common < stepsB.size) stepsB[common].nodeIndex else b.index

        val start = minOf(idxA, idxB).coerceIn(0, row.size)
        val endRaw = when {
            common < stepsA.size && common < stepsB.size -> maxOf(idxA, idxB) + 1
            common < stepsA.size -> maxOf(idxA + 1, idxB)
            common < stepsB.size -> maxOf(idxA, idxB + 1)
            else -> maxOf(idxA, idxB)
        }
        val end = endRaw.coerceIn(start, row.size)
        return NormalizedRange(lcaPath, start, end)
    }

    fun selectedNodes(root: RowNode, selection: Selection): List<MathNode> {
        val range = normalizeSelection(root, selection)
        if (range.isEmpty) return emptyList()
        val row = rowAt(root, range.path) ?: return emptyList()
        return row.children.subList(range.start, range.end)
    }
}
