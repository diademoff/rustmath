package org.rustmath.editor.engine

import org.rustmath.editor.model.ContextCapabilities
import org.rustmath.editor.model.EditorState
import org.rustmath.editor.model.MathNode
import org.rustmath.editor.model.RowNode
import org.rustmath.editor.model.Selection
import org.rustmath.editor.model.SlotPath
import org.rustmath.editor.model.SlotStep
import org.rustmath.editor.model.TreeOps
import org.rustmath.editor.model.digitToken

internal object StructureOps {
    private data class SlurpTarget(
        val parentPath: SlotPath,
        val nodeIndex: Int,
        val slotIndex: Int,
        val wrapper: MathNode,
        val currentSlot: RowNode,
        val bounds: Pair<Int, Int>,
    )

    fun capabilities(state: EditorState): ContextCapabilities {
        val range = TreeOps.normalizeSelection(state.root, state.selection)
        val enclosing = findEnclosingNode(state.root, range.path)
        val enclosingFrac = findEnclosingOfType<MathNode.Fraction>(state.root, range.path)
        val enclosingRoot = findTargetOrEnclosing<MathNode.Root>(state)
        val enclosingInt = findTargetOrEnclosing<MathNode.IntegralNode>(state)
        val enclosingSys = findEnclosingOfType<MathNode.SystemNode>(state.root, range.path)
        val enclosingMat = findEnclosingOfType<MathNode.MatrixNode>(state.root, range.path)
        val expanded = SelectionOps.expandSelection(state.root, state.selection)

        val canUnwrapEnclosing = when (val enc = enclosing?.first) {
            null, is MathNode.SystemNode, is MathNode.MatrixNode, is MathNode.Binom,
            is MathNode.DerivHead, is MathNode.LimitHead, is MathNode.SigmaHead,
            -> false

            is MathNode.Fraction -> enc.num.isEmpty || enc.den.isEmpty
            is MathNode.MixedFraction -> enc.whole.isEmpty || (enc.num.isEmpty && enc.den.isEmpty)
            else -> true
        }

        return ContextCapabilities(
            canExpandSelection = !state.isEmpty && expanded != state.selection,
            canShrinkSelection = !range.isEmpty,
            hasSelection = !range.isEmpty,
            canSlurpRight = canSlurpRightNow(state),
            canUnwrap = canUnwrapEnclosing,
            canConvertSqrtToNthRoot = enclosingRoot != null && enclosingRoot.first.degree == null,
            canConvertNthRootToSqrt = enclosingRoot != null && enclosingRoot.first.degree != null,
            canToggleIntegralBounds = enclosingInt != null,
            canSwapFraction = enclosingFrac != null,
            insideSystem = enclosingSys != null,
            canRemoveSystemRow = enclosingSys != null && enclosingSys.first.rows.size > 2,
            insideMatrix = enclosingMat != null,
            canCutOrCopy = !range.isEmpty,
            canPaste = !state.clipboard.isNullOrEmpty(),
            canUndo = state.canUndo,
            canRedo = state.canRedo,
        )
    }

    fun canSlurpRightNow(state: EditorState): Boolean = resolveSlurpTarget(state) != null

    fun slurpRight(state: EditorState): EditorState {
        val target = resolveSlurpTarget(state) ?: return state
        val parentRow = TreeOps.rowAt(state.root, target.parentPath) ?: return state
        val pulled = parentRow.children.subList(target.bounds.first, target.bounds.second).toList()
        val updatedSlot = RowNode(target.currentSlot.children + pulled)
        val updatedWrapper = target.wrapper.withSlot(target.slotIndex, updatedSlot)

        val newRoot = TreeOps.replaceRow(state.root, target.parentPath) { r ->
            val list = r.children.toMutableList()
            list.subList(target.bounds.first, target.bounds.second).clear()
            list[target.nodeIndex] = updatedWrapper
            RowNode(list)
        }
        return MathEditorEngine.mutate(state, newRoot, Selection.collapsed(state.cursor.path, updatedSlot.size))
    }

    fun unwrapCurrent(state: EditorState): EditorState {
        val range = TreeOps.normalizeSelection(state.root, state.selection)
        val enclosing = findEnclosingNode(state.root, range.path) ?: return state
        val (node, parentPath, nodeIndex) = enclosing
        if (node is MathNode.SystemNode || node is MathNode.MatrixNode || node is MathNode.Binom ||
            node is MathNode.DerivHead || node is MathNode.LimitHead || node is MathNode.SigmaHead
        ) {
            return state
        }

        val replacement: List<MathNode> = when (node) {
            is MathNode.Fraction -> when {
                node.den.isEmpty -> node.num.children
                node.num.isEmpty -> node.den.children
                else -> return state
            }

            is MathNode.MixedFraction -> when {
                node.num.isEmpty && node.den.isEmpty -> node.whole.children
                node.whole.isEmpty -> listOf(MathNode.Fraction(node.num, node.den))
                else -> return state
            }

            is MathNode.Sup, is MathNode.Sub -> emptyList()
            else -> node.slotAt(node.primarySlotIndex).children
        }
        return DeleteOps.spliceGrouped(state, parentPath, nodeIndex, replacement, cursorAtEnd = true)
    }

    fun convertSqrtToNthRoot(state: EditorState, defaultDegree: String): EditorState {
        val found = findTargetOrEnclosing<MathNode.Root>(state) ?: return state
        val (rootNode, parentPath, nodeIndex) = found
        if (rootNode.degree != null) return state
        val degTokens = defaultDegree.map { digitToken(it) }
        val updated = rootNode.copy(degree = RowNode(degTokens))
        val degreePath = parentPath.child(nodeIndex, 0)
        val sel = if (degTokens.isNotEmpty()) {
            Selection.range(degreePath, 0, degTokens.size)
        } else {
            Selection.collapsed(degreePath, 0)
        }
        return replaceNode(state, parentPath, nodeIndex, updated, sel)
    }

    fun convertNthRootToSqrt(state: EditorState): EditorState {
        val found = findTargetOrEnclosing<MathNode.Root>(state) ?: return state
        val (rootNode, parentPath, nodeIndex) = found
        if (rootNode.degree == null) return state
        val updated = rootNode.copy(degree = null)
        return replaceNode(
            state,
            parentPath,
            nodeIndex,
            updated,
            Selection.collapsed(parentPath.child(nodeIndex, 1), updated.radicand.size),
        )
    }

    fun toggleRootDegree(state: EditorState): EditorState {
        val found = findTargetOrEnclosing<MathNode.Root>(state) ?: return state
        val (rootNode, parentPath, nodeIndex) = found
        return if (rootNode.degree == null) {
            val updated = rootNode.copy(degree = RowNode())
            replaceNode(state, parentPath, nodeIndex, updated, Selection.collapsed(parentPath.child(nodeIndex, 0), 0))
        } else {
            val updated = rootNode.copy(degree = null)
            replaceNode(state, parentPath, nodeIndex, updated, Selection.collapsed(parentPath.child(nodeIndex, 1), updated.radicand.size))
        }
    }

    fun toggleIntegralBounds(state: EditorState): EditorState {
        val found = findTargetOrEnclosing<MathNode.IntegralNode>(state) ?: return state
        val (intNode, parentPath, nodeIndex) = found
        return if (!intNode.isDefinite) {
            val updated = intNode.copy(lower = RowNode(), upper = RowNode())
            replaceNode(state, parentPath, nodeIndex, updated, Selection.collapsed(parentPath.child(nodeIndex, 0), 0))
        } else {
            val updated = intNode.copy(lower = null, upper = null)
            replaceNode(state, parentPath, nodeIndex, updated, Selection.collapsed(parentPath.child(nodeIndex, 2), updated.body.size))
        }
    }

    fun swapFraction(state: EditorState): EditorState {
        val found = findEnclosingOfType<MathNode.Fraction>(state.root, state.cursor.path) ?: return state
        val (fracNode, parentPath, nodeIndex) = found
        val swapped = MathNode.Fraction(num = fracNode.den, den = fracNode.num)
        return replaceNode(state, parentPath, nodeIndex, swapped, Selection.collapsed(parentPath.child(nodeIndex, 0), swapped.num.size))
    }

    fun addSystemRow(state: EditorState, explicitTarget: NodeTarget? = null): EditorState {
        val found = resolveExplicitOrEnclosing<MathNode.SystemNode>(state, explicitTarget) ?: return state
        val (sysNode, parentPath, nodeIndex) = found
        if (sysNode.rows.size >= 4) return state
        val updated = sysNode.copy(rows = sysNode.rows + RowNode())
        return replaceNode(state, parentPath, nodeIndex, updated, Selection.collapsed(parentPath.child(nodeIndex, updated.rows.lastIndex), 0))
    }

    fun removeSystemRow(state: EditorState): EditorState {
        val found = findEnclosingOfType<MathNode.SystemNode>(state.root, state.cursor.path) ?: return state
        val (sysNode, parentPath, nodeIndex) = found
        if (sysNode.rows.size <= 2) return state
        val targetSlot = state.cursor.path.steps
            .getOrNull(parentPath.depth)?.slotIndex
            ?.coerceIn(0, sysNode.rows.lastIndex)
            ?: sysNode.rows.lastIndex
        val updatedRows = sysNode.rows.toMutableList().also { it.removeAt(targetSlot) }
        val updated = sysNode.copy(rows = updatedRows)
        val focusSlot = (targetSlot - 1).coerceAtLeast(0)
        return replaceNode(state, parentPath, nodeIndex, updated, Selection.collapsed(parentPath.child(nodeIndex, focusSlot), updatedRows[focusSlot].size))
    }

    fun addMatrixRow(state: EditorState, explicitTarget: NodeTarget? = null): EditorState {
        val found = resolveExplicitOrEnclosing<MathNode.MatrixNode>(state, explicitTarget) ?: return state
        val (mat, parentPath, nodeIndex) = found
        if (mat.rowCount >= MathNode.MatrixNode.MAX_DIM) return state
        val newRow = List(mat.colCount) { RowNode() }
        val updated = mat.copy(rows = mat.rows + listOf(newRow))
        val focusSlot = updated.slotIndexOf(updated.rowCount - 1, 0)
        return replaceNode(state, parentPath, nodeIndex, updated, Selection.collapsed(parentPath.child(nodeIndex, focusSlot), 0))
    }

    fun addMatrixCol(state: EditorState, explicitTarget: NodeTarget? = null): EditorState {
        val found = resolveExplicitOrEnclosing<MathNode.MatrixNode>(state, explicitTarget) ?: return state
        val (mat, parentPath, nodeIndex) = found
        if (mat.colCount >= MathNode.MatrixNode.MAX_DIM) return state
        val updatedRows = mat.rows.map { it + RowNode() }
        val updated = mat.copy(rows = updatedRows)
        val focusSlot = updated.slotIndexOf(0, updated.colCount - 1)
        return replaceNode(state, parentPath, nodeIndex, updated, Selection.collapsed(parentPath.child(nodeIndex, focusSlot), 0))
    }

    fun removeMatrixRow(state: EditorState): EditorState {
        val found = findEnclosingOfType<MathNode.MatrixNode>(state.root, state.cursor.path) ?: return state
        val (mat, parentPath, nodeIndex) = found
        if (mat.rowCount <= 1) return state
        val curSlot = state.cursor.path.steps.getOrNull(parentPath.depth)?.slotIndex ?: 0
        val r = mat.rowOf(curSlot).coerceIn(0, mat.rowCount - 1)
        val c = mat.colOf(curSlot).coerceIn(0, mat.colCount - 1)
        val updatedRows = mat.rows.toMutableList().also { it.removeAt(r) }
        val updated = mat.copy(rows = updatedRows)
        val nextR = (r - 1).coerceAtLeast(0)
        val focusSlot = updated.slotIndexOf(nextR, c)
        return replaceNode(state, parentPath, nodeIndex, updated, Selection.collapsed(parentPath.child(nodeIndex, focusSlot), updated.slotAt(focusSlot).size))
    }

    fun removeMatrixCol(state: EditorState): EditorState {
        val found = findEnclosingOfType<MathNode.MatrixNode>(state.root, state.cursor.path) ?: return state
        val (mat, parentPath, nodeIndex) = found
        if (mat.colCount <= 1) return state
        val curSlot = state.cursor.path.steps.getOrNull(parentPath.depth)?.slotIndex ?: 0
        val r = mat.rowOf(curSlot).coerceIn(0, mat.rowCount - 1)
        val c = mat.colOf(curSlot).coerceIn(0, mat.colCount - 1)
        val updatedRows = mat.rows.map { row -> row.toMutableList().also { it.removeAt(c) } }
        val updated = mat.copy(rows = updatedRows)
        val nextC = (c - 1).coerceAtLeast(0)
        val focusSlot = updated.slotIndexOf(r, nextC)
        return replaceNode(state, parentPath, nodeIndex, updated, Selection.collapsed(parentPath.child(nodeIndex, focusSlot), updated.slotAt(focusSlot).size))
    }

    private fun resolveSlurpTarget(state: EditorState): SlurpTarget? {
        if (state.hasSelection) return null
        val cursor = state.cursor
        val parentPath = cursor.path.parent() ?: return null
        val step = cursor.path.lastStep() ?: return null
        val parentRow = TreeOps.rowAt(state.root, parentPath) ?: return null
        val wrapper = parentRow.children.getOrNull(step.nodeIndex) ?: return null
        if (wrapper is MathNode.SystemNode || wrapper is MathNode.MatrixNode || wrapper is MathNode.Binom) return null
        if (step.slotIndex != wrapper.primarySlotIndex || !wrapper.hasSlot(step.slotIndex)) return null
        val currentSlot = wrapper.slotAt(step.slotIndex)
        if (cursor.index != currentSlot.size) return null
        val allowBinaryOp = !currentSlot.isEmpty && (
            wrapper is MathNode.Root ||
                wrapper is MathNode.Abs
            )
        val bounds = SelectionOps.followingSlurpBounds(parentRow, step.nodeIndex + 1, allowBinaryOp) ?: return null
        return SlurpTarget(parentPath, step.nodeIndex, step.slotIndex, wrapper, currentSlot, bounds)
    }

    private fun replaceNode(
        state: EditorState,
        parentPath: SlotPath,
        nodeIndex: Int,
        replacement: MathNode,
        nextSel: Selection,
    ): EditorState {
        val newRoot = TreeOps.replaceRow(state.root, parentPath) { r ->
            val list = r.children.toMutableList()
            list[nodeIndex] = replacement
            RowNode(list.toList())
        }
        return MathEditorEngine.mutate(state, newRoot, nextSel)
    }

    private fun findEnclosingNode(root: RowNode, path: SlotPath): Triple<MathNode, SlotPath, Int>? {
        val step = path.lastStep() ?: return null
        val parentPath = path.parent() ?: return null
        val parentRow = TreeOps.rowAt(root, parentPath) ?: return null
        val node = parentRow.children.getOrNull(step.nodeIndex) ?: return null
        return Triple(node, parentPath, step.nodeIndex)
    }

    private inline fun <reified T : MathNode> findTargetOrEnclosing(state: EditorState): Triple<T, SlotPath, Int>? {
        val range = TreeOps.normalizeSelection(state.root, state.selection)
        if (range.length == 1) {
            val row = TreeOps.rowAt(state.root, range.path)
            val selected = row?.children?.getOrNull(range.start)
            if (selected is T) return Triple(selected, range.path, range.start)
        }
        return findEnclosingOfType(state.root, range.path)
    }

    private inline fun <reified T : MathNode> resolveExplicitOrEnclosing(
        state: EditorState,
        explicitTarget: NodeTarget?,
    ): Triple<T, SlotPath, Int>? {
        if (explicitTarget != null) {
            val row = TreeOps.rowAt(state.root, explicitTarget.parentPath) ?: return null
            val node = row.children.getOrNull(explicitTarget.nodeIndex) as? T ?: return null
            return Triple(node, explicitTarget.parentPath, explicitTarget.nodeIndex)
        }
        return findTargetOrEnclosing(state)
    }

    private inline fun <reified T : MathNode> findEnclosingOfType(
        root: RowNode,
        startPath: SlotPath,
    ): Triple<T, SlotPath, Int>? {
        var path = startPath
        while (!path.isRoot) {
            val step = path.lastStep() ?: break
            val parentPath = path.parent() ?: break
            val parentRow = TreeOps.rowAt(root, parentPath) ?: break
            val node = parentRow.children.getOrNull(step.nodeIndex)
            if (node is T) return Triple(node, parentPath, step.nodeIndex)
            path = parentPath
        }
        return null
    }

    internal fun backspaceInMixedFraction(
        state: EditorState,
        node: MathNode.MixedFraction,
        parentPath: SlotPath,
        step: SlotStep,
    ): EditorState = when (step.slotIndex) {
        2 -> when {
            node.den.isEmpty && node.num.isEmpty ->
                DeleteOps.spliceGrouped(state, parentPath, step.nodeIndex, node.whole.children, cursorAtEnd = true)

            else -> MathEditorEngine.applySelectionWithBlurNorm(
                state,
                Selection.collapsed(parentPath.child(step.nodeIndex, 1), node.num.size),
            )
        }

        1 -> when {
            node.num.isEmpty && node.den.isEmpty ->
                DeleteOps.spliceGrouped(state, parentPath, step.nodeIndex, node.whole.children, cursorAtEnd = true)

            else -> MathEditorEngine.applySelectionWithBlurNorm(
                state,
                Selection.collapsed(parentPath.child(step.nodeIndex, 0), node.whole.size),
            )
        }

        0 -> when {
            node.whole.isEmpty && node.num.isEmpty && node.den.isEmpty ->
                DeleteOps.spliceGrouped(state, parentPath, step.nodeIndex, emptyList(), cursorAtEnd = false)

            node.whole.isEmpty -> replaceNode(
                state,
                parentPath,
                step.nodeIndex,
                MathNode.Fraction(node.num, node.den),
                Selection.collapsed(parentPath.child(step.nodeIndex, 0), 0),
            )

            else -> MathEditorEngine.applySelectionWithBlurNorm(state, Selection.collapsed(parentPath, step.nodeIndex))
        }

        else -> state
    }
}
