package org.rustmath.editor.engine

import org.rustmath.editor.analysis.RowAnalyzer
import org.rustmath.editor.model.Cursor
import org.rustmath.editor.model.EditorState
import org.rustmath.editor.model.NormalizedRange
import org.rustmath.editor.model.RowNode
import org.rustmath.editor.model.Selection
import org.rustmath.editor.model.SlotPath
import org.rustmath.editor.model.SlotStep
import org.rustmath.editor.model.TreeOps

/**
 * Pure structural range drag-and-drop (`EditorCommand.MoveRange`) operating in a single atomic undo step:
 * - Forbids dropping strictly inside or on the boundary of [from] or into any descendant of [from].
 * - Remaps target paths and indices cleanly across both same-row and cross-row moves.
 * - Preserves WYSIWYG token adjacency (`RowNode` stores adjacent tokens directly; `ProtocolSerializer` groups contiguous digits).
 */
object MoveRangeOps {
    fun canDropAt(root: RowNode, from: NormalizedRange, to: Cursor): Boolean {
        if (from.isEmpty) return false
        val fromRow = TreeOps.rowAt(root, from.path) ?: return false
        if (from.start < 0 || from.end > fromRow.size || from.start >= from.end) return false
        val toRow = TreeOps.rowAt(root, to.path) ?: return false
        if (to.index !in 0..toRow.size) return false
        if (to.index in RowAnalyzer.analyze(toRow).forbiddenCaretIndices) return false

        // Dropping inside or on the edges of `from` in the same row is a no-op / forbidden.
        if (to.path == from.path && to.index in from.start..from.end) return false

        // Dropping inside any descendant slot of a moved node would create a cycle.
        if (from.path.isPrefixOf(to.path) && to.path.depth > from.path.depth) {
            val nextStep = to.path.steps[from.path.depth]
            if (nextStep.nodeIndex in from.start until from.end) return false
        }
        return true
    }

    fun moveRange(state: EditorState, from: NormalizedRange, to: Cursor): EditorState {
        if (!canDropAt(state.root, from, to)) return state
        val fromRow = TreeOps.rowAt(state.root, from.path) ?: return state
        val movedNodes = fromRow.children.subList(from.start, from.end).toList()
        if (movedNodes.isEmpty()) return state

        if (from.path == to.path) {
            val adjustedIdx = if (to.index > from.end) to.index - movedNodes.size else to.index
            val newRoot = TreeOps.replaceRow(state.root, from.path) { r ->
                val list = r.children.toMutableList()
                list.subList(from.start, from.end).clear()
                list.addAll(adjustedIdx, movedNodes)
                RowNode(list.toList())
            }
            val destRow = TreeOps.rowAt(newRoot, from.path) ?: newRoot
            val finalCursor = NavigationOps.skipForbiddenRight(destRow, from.path, adjustedIdx + movedNodes.size)
            return MathEditorEngine.mutate(
                state,
                newRoot,
                Selection.collapsed(finalCursor),
                linearSlotPath = null,
                swallowNextOpenParen = false,
                hardwareParenExitPath = null,
            )
        }

        // Cross-row move: remove source slice first, then remap target path if `from.path` is a strict prefix.
        val remappedTargetPath = remapPathAfterRemoval(from, to.path)
        val withoutSource = TreeOps.replaceRow(state.root, from.path) { r ->
            val list = r.children.toMutableList()
            list.subList(from.start, from.end).clear()
            RowNode(list.toList())
        }
        val targetRow = TreeOps.rowAt(withoutSource, remappedTargetPath) ?: return state
        if (to.index !in 0..targetRow.size) return state
        val newRoot = TreeOps.replaceRow(withoutSource, remappedTargetPath) { r ->
            val list = r.children.toMutableList()
            list.addAll(to.index, movedNodes)
            RowNode(list.toList())
        }
        val destRow = TreeOps.rowAt(newRoot, remappedTargetPath) ?: newRoot
        val finalCursor = NavigationOps.skipForbiddenRight(destRow, remappedTargetPath, to.index + movedNodes.size)
        return MathEditorEngine.mutate(
            state,
            newRoot,
            Selection.collapsed(finalCursor),
            linearSlotPath = null,
            swallowNextOpenParen = false,
            hardwareParenExitPath = null,
        )
    }

    private fun remapPathAfterRemoval(from: NormalizedRange, targetPath: SlotPath): SlotPath {
        if (!from.path.isPrefixOf(targetPath) || targetPath.depth <= from.path.depth) {
            return targetPath
        }
        val branchIdx = from.path.depth
        val branchStep = targetPath.steps[branchIdx]
        // Descendants in `from.start until from.end` are already rejected by `canDropAt`.
        if (branchStep.nodeIndex < from.end) return targetPath
        val updatedSteps = targetPath.steps.toMutableList()
        updatedSteps[branchIdx] = SlotStep(branchStep.nodeIndex - from.length, branchStep.slotIndex)
        return SlotPath(updatedSteps.toList())
    }
}
