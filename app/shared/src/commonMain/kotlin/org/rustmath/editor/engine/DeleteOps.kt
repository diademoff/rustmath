package org.rustmath.editor.engine

import org.rustmath.editor.analysis.RowAnalyzer
import org.rustmath.editor.model.EditorState
import org.rustmath.editor.model.MathNode
import org.rustmath.editor.model.RowNode
import org.rustmath.editor.model.Selection
import org.rustmath.editor.model.SlotPath
import org.rustmath.editor.model.SlotStep
import org.rustmath.editor.model.TokenKind
import org.rustmath.editor.model.TreeOps
import org.rustmath.editor.model.allSlotsEmpty
import org.rustmath.editor.model.isLParen
import org.rustmath.editor.model.isRParen
import org.rustmath.editor.model.lparenToken
import org.rustmath.editor.model.rparenToken

internal object DeleteOps {
    fun backspace(state: EditorState): EditorState {
        val range = TreeOps.normalizeSelection(state.root, state.selection)
        if (!range.isEmpty) {
            val newRoot = TreeOps.replaceRow(state.root, range.path) { r ->
                val list = r.children.toMutableList()
                list.subList(range.start, range.end).clear()
                RowNode(list.toList())
            }
            return MathEditorEngine.mutate(state, newRoot, Selection.collapsed(range.path, range.start))
        }

        val cursor = TreeOps.clampCursor(state.root, state.selection.focus)
        val row = TreeOps.rowAt(state.root, cursor.path) ?: return state

        if (cursor.index > 0) {
            return backspaceWithinRow(state, cursor.path, row, cursor.index)
        }

        val step = cursor.path.lastStep() ?: return state
        val parentPath = cursor.path.parent() ?: return state
        val parentRow = TreeOps.rowAt(state.root, parentPath) ?: return state
        val parentNode = parentRow.children.getOrNull(step.nodeIndex) ?: return state
        return backspaceAtSlotStart(state, parentNode, parentPath, step, row)
    }

    fun deleteForward(state: EditorState): EditorState {
        if (state.hasSelection) return backspace(state)
        if (StructureOps.canSlurpRightNow(state)) return StructureOps.slurpRight(state)

        val cursor = state.cursor
        val row = TreeOps.rowAt(state.root, cursor.path) ?: return state
        if (cursor.index >= row.size) return state

        val analysis = RowAnalyzer.analyze(row)
        val headGroup = analysis.headGroupByHead[cursor.index]
        if (headGroup != null && headGroup.hasExplicitParen) {
            val pair = analysis.pairForOpen(headGroup.openParenIdx)
            if (pair != null && pair.isEmptyGroup) {
                val endDel = if (pair.closeIdx >= 0) pair.closeIdx + 1 else headGroup.openParenIdx + 1
                return deleteRange(state, cursor.path, headGroup.headIdx, endDel)
            }
        }

        val next = row.children[cursor.index]
        val after = row.children.getOrNull(cursor.index + 1)
        if (next.isLParen() && after != null && after.isRParen()) {
            return deleteRange(state, cursor.path, cursor.index, cursor.index + 2)
        }
        val active = next.activeSlotIndices()
        if (active.isEmpty() || next.allSlotsEmpty()) {
            return deleteRange(state, cursor.path, cursor.index, cursor.index + 1)
        }
        return MathEditorEngine.applySelectionWithBlurNorm(
            state,
            Selection.collapsed(cursor.path.child(cursor.index, active.first()), 0),
        )
    }

    private fun backspaceWithinRow(
        state: EditorState,
        path: SlotPath,
        row: RowNode,
        cursorIdx: Int,
    ): EditorState {
        val analysis = RowAnalyzer.analyze(row)
        val prev = row.children[cursorIdx - 1]
        val next = row.children.getOrNull(cursorIdx)

        // Strip prefix head on `⌫` immediately after its `(` (`sin(|x+1)` -> `|(x+1)`),
        // or delete head + `(` (+ empty `)`) atomically when the argument group is empty (`sin(|` -> `|`).
        val headAtOpen = analysis.headGroupByOpen[cursorIdx - 1]
        if (headAtOpen != null) {
            val pair = analysis.pairForOpen(cursorIdx - 1)
            return if (pair != null && pair.isEmptyGroup) {
                val endDel = if (pair.closeIdx >= 0) pair.closeIdx + 1 else cursorIdx
                deleteRange(state, path, headAtOpen.headIdx, endDel)
            } else {
                deleteRange(state, path, headAtOpen.headIdx, headAtOpen.openParenIdx)
            }
        }

        // Atomic deletion of an empty `()` pair from inside `(|)` or immediately after `()|`.
        if (prev.isLParen() && next != null && next.isRParen()) {
            return deleteRange(state, path, cursorIdx - 1, cursorIdx + 1)
        }
        if (prev.isRParen() && cursorIdx >= 2 && row.children[cursorIdx - 2].isLParen()) {
            val emptyHead = analysis.headGroupByOpen[cursorIdx - 2]
            val startDel = emptyHead?.headIdx ?: (cursorIdx - 2)
            return deleteRange(state, path, startDel, cursorIdx)
        }

        val active = prev.activeSlotIndices()
        if (active.isEmpty() || prev.allSlotsEmpty()) {
            return deleteRange(state, path, cursorIdx - 1, cursorIdx)
        }
        val lastSlotIdx = active.last()
        val lastSlot = prev.slotAt(lastSlotIdx)
        val lastSlotPath = path.child(cursorIdx - 1, lastSlotIdx)
        // Phase 5 rule: after `Sup`/`Sub`/`Fraction`/`Root`/`Abs`, delete the single rightmost leaf
        // immediately while keeping the slot open for 1 beat (`x²|` + `⌫` -> `x^□|`, 2nd `⌫` -> `x|`).
        if (isLeafDeletableContainer(prev) && !lastSlot.isEmpty) {
            return deleteRightmostLeafInSlot(state, lastSlotPath, lastSlot)
        }
        return MathEditorEngine.applySelectionWithBlurNorm(
            state,
            Selection.collapsed(lastSlotPath, lastSlot.size),
        )
    }

    private fun isLeafDeletableContainer(node: MathNode): Boolean =
        node is MathNode.Sup || node is MathNode.Sub || node is MathNode.Fraction || node is MathNode.MixedFraction ||
            node is MathNode.Root || node is MathNode.Abs

    private fun deleteRightmostLeafInSlot(state: EditorState, slotPath: SlotPath, slotRow: RowNode): EditorState {
        var curPath = slotPath
        var curRow = slotRow
        while (!curRow.isEmpty) {
            val lastIdx = curRow.size - 1
            val lastNode = curRow.children[lastIdx]
            if (isLeafDeletableContainer(lastNode)) {
                val active = lastNode.activeSlotIndices()
                if (active.isEmpty() || lastNode.allSlotsEmpty()) {
                    return deleteRange(state, curPath, lastIdx, lastIdx + 1)
                }
                val innerSlotIdx = active.last()
                val innerSlot = lastNode.slotAt(innerSlotIdx)
                val innerPath = curPath.child(lastIdx, innerSlotIdx)
                if (innerSlot.isEmpty) {
                    return MathEditorEngine.applySelectionWithBlurNorm(state, Selection.collapsed(innerPath, 0))
                }
                curPath = innerPath
                curRow = innerSlot
                continue
            }
            val active = lastNode.activeSlotIndices()
            if (active.isEmpty() || lastNode.allSlotsEmpty()) {
                return deleteRange(state, curPath, lastIdx, lastIdx + 1)
            }
            val innerSlotIdx = active.last()
            val innerSlot = lastNode.slotAt(innerSlotIdx)
            return MathEditorEngine.applySelectionWithBlurNorm(
                state,
                Selection.collapsed(curPath.child(lastIdx, innerSlotIdx), innerSlot.size),
            )
        }
        return MathEditorEngine.applySelectionWithBlurNorm(state, Selection.collapsed(curPath, 0))
    }

    private fun backspaceAtSlotStart(
        state: EditorState,
        parentNode: MathNode,
        parentPath: SlotPath,
        step: SlotStep,
        row: RowNode,
    ): EditorState = when (parentNode) {
        is MathNode.Sup, is MathNode.Sub -> {
            if (row.isEmpty) {
                val parentRow = TreeOps.rowAt(state.root, parentPath)
                val parentAnalysis = parentRow?.let { RowAnalyzer.analyze(it) }
                val logGroup = if (parentNode is MathNode.Sub && parentRow != null && parentAnalysis != null) {
                    parentAnalysis.headGroups.firstOrNull { g ->
                        g.subIdx == step.nodeIndex && (parentRow.children[g.headIdx] as? MathNode.FuncHead)?.name == "log"
                    }
                } else {
                    null
                }
                if (logGroup != null && parentAnalysis != null) {
                    val pair = if (logGroup.openParenIdx >= 0) parentAnalysis.pairForOpen(logGroup.openParenIdx) else null
                    val endDel = if (pair != null && pair.isEmptyGroup) {
                        if (pair.closeIdx >= 0) pair.closeIdx + 1 else logGroup.openParenIdx + 1
                    } else if (logGroup.openParenIdx >= 0) {
                        logGroup.openParenIdx
                    } else {
                        logGroup.afterHeadModsIdx
                    }
                    deleteRange(state, parentPath, logGroup.headIdx, endDel)
                } else {
                    spliceReplacement(state, parentPath, step.nodeIndex, emptyList(), cursorOffset = 0)
                }
            } else {
                val target = NavigationOps.moveLeft(state.root, state.cursor)
                MathEditorEngine.applySelectionWithBlurNorm(state, Selection.collapsed(target))
            }
        }

        is MathNode.Abs -> spliceGrouped(state, parentPath, step.nodeIndex, parentNode.inner.children, cursorAtEnd = false)
        is MathNode.Root -> backspaceInRoot(state, parentNode, parentPath, step)
        is MathNode.DerivHead -> backspaceInDerivHead(state, parentNode, parentPath, step)
        is MathNode.Fraction -> backspaceInFraction(state, parentNode, parentPath, step)
        is MathNode.MixedFraction -> StructureOps.backspaceInMixedFraction(state, parentNode, parentPath, step)
        is MathNode.IntegralNode -> backspaceInIntegral(state, parentNode, parentPath, step)
        is MathNode.SystemNode -> backspaceInSystem(state, parentNode, parentPath, step, row)
        is MathNode.MatrixNode -> backspaceInMatrix(state, parentNode, parentPath, step)
        is MathNode.Binom -> {
            if (parentNode.allSlotsEmpty()) {
                spliceReplacement(state, parentPath, step.nodeIndex, emptyList(), cursorOffset = 0)
            } else if (step.slotIndex == 1) {
                MathEditorEngine.applySelectionWithBlurNorm(
                    state,
                    Selection.collapsed(parentPath.child(step.nodeIndex, 0), parentNode.n.size),
                )
            } else {
                MathEditorEngine.applySelectionWithBlurNorm(state, Selection.collapsed(parentPath, step.nodeIndex))
            }
        }

        else -> {
            val active = parentNode.activeSlotIndices()
            val pos = active.indexOf(step.slotIndex)
            when {
                parentNode.allSlotsEmpty() ->
                    spliceReplacement(state, parentPath, step.nodeIndex, emptyList(), cursorOffset = 0)

                pos > 0 -> {
                    val prevIdx = active[pos - 1]
                    MathEditorEngine.applySelectionWithBlurNorm(
                        state,
                        Selection.collapsed(parentPath.child(step.nodeIndex, prevIdx), parentNode.slotAt(prevIdx).size),
                    )
                }

                else -> MathEditorEngine.applySelectionWithBlurNorm(state, Selection.collapsed(parentPath, step.nodeIndex))
            }
        }
    }

    private fun backspaceInRoot(
        state: EditorState,
        node: MathNode.Root,
        parentPath: SlotPath,
        step: SlotStep,
    ): EditorState = when (step.slotIndex) {
        1 -> {
            val deg = node.degree
            if (deg != null && !deg.isEmpty) {
                MathEditorEngine.applySelectionWithBlurNorm(
                    state,
                    Selection.collapsed(parentPath.child(step.nodeIndex, 0), deg.size),
                )
            } else {
                spliceGrouped(state, parentPath, step.nodeIndex, node.radicand.children, cursorAtEnd = false)
            }
        }

        0 -> {
            val deg = node.degree
            if (deg == null || deg.isEmpty) {
                if (node.radicand.isEmpty) {
                    spliceReplacement(state, parentPath, step.nodeIndex, emptyList(), cursorOffset = 0)
                } else {
                    val converted = node.copy(degree = null)
                    replaceNode(state, parentPath, step.nodeIndex, converted, Selection.collapsed(parentPath.child(step.nodeIndex, 1), 0))
                }
            } else {
                MathEditorEngine.applySelectionWithBlurNorm(state, Selection.collapsed(parentPath, step.nodeIndex))
            }
        }

        else -> state
    }

    private fun backspaceInDerivHead(
        state: EditorState,
        node: MathNode.DerivHead,
        parentPath: SlotPath,
        step: SlotStep,
    ): EditorState = when (step.slotIndex) {
        0 -> {
            val ord = node.order
            if (ord == null || ord.isEmpty) {
                val collapsed = node.copy(order = null)
                replaceNode(state, parentPath, step.nodeIndex, collapsed, Selection.collapsed(parentPath.child(step.nodeIndex, 1), 0))
            } else {
                MathEditorEngine.applySelectionWithBlurNorm(state, Selection.collapsed(parentPath, step.nodeIndex))
            }
        }

        1 -> {
            val ord = node.order
            if (ord != null && !ord.isEmpty) {
                MathEditorEngine.applySelectionWithBlurNorm(state, Selection.collapsed(parentPath.child(step.nodeIndex, 0), ord.size))
            } else if (node.allSlotsEmpty()) {
                spliceReplacement(state, parentPath, step.nodeIndex, emptyList(), cursorOffset = 0)
            } else {
                MathEditorEngine.applySelectionWithBlurNorm(state, Selection.collapsed(parentPath, step.nodeIndex))
            }
        }

        else -> state
    }

    private fun backspaceInFraction(
        state: EditorState,
        node: MathNode.Fraction,
        parentPath: SlotPath,
        step: SlotStep,
    ): EditorState = when (step.slotIndex) {
        1 -> {
            if (node.den.isEmpty) {
                spliceGrouped(state, parentPath, step.nodeIndex, node.num.children, cursorAtEnd = true)
            } else {
                MathEditorEngine.applySelectionWithBlurNorm(
                    state,
                    Selection.collapsed(parentPath.child(step.nodeIndex, 0), node.num.size),
                )
            }
        }

        0 -> when {
            node.den.isEmpty -> spliceGrouped(state, parentPath, step.nodeIndex, node.num.children, cursorAtEnd = false)
            node.num.isEmpty -> spliceGrouped(state, parentPath, step.nodeIndex, node.den.children, cursorAtEnd = false)
            else -> MathEditorEngine.applySelectionWithBlurNorm(state, Selection.collapsed(parentPath, step.nodeIndex))
        }

        else -> state
    }

    private fun backspaceInIntegral(
        state: EditorState,
        node: MathNode.IntegralNode,
        parentPath: SlotPath,
        step: SlotStep,
    ): EditorState = when (step.slotIndex) {
        0 -> {
            if (node.lower?.isEmpty == true && node.upper?.isEmpty == true) {
                val collapsed = node.copy(lower = null, upper = null)
                replaceNode(state, parentPath, step.nodeIndex, collapsed, Selection.collapsed(parentPath.child(step.nodeIndex, 2), 0))
            } else {
                MathEditorEngine.applySelectionWithBlurNorm(state, Selection.collapsed(parentPath, step.nodeIndex))
            }
        }

        1 -> {
            if (node.lower?.isEmpty == true && node.upper?.isEmpty == true) {
                val collapsed = node.copy(lower = null, upper = null)
                replaceNode(state, parentPath, step.nodeIndex, collapsed, Selection.collapsed(parentPath.child(step.nodeIndex, 2), 0))
            } else {
                val lowerSize = node.lower?.size ?: 0
                MathEditorEngine.applySelectionWithBlurNorm(state, Selection.collapsed(parentPath.child(step.nodeIndex, 0), lowerSize))
            }
        }

        2 -> when {
            node.isDefinite -> MathEditorEngine.applySelectionWithBlurNorm(
                state,
                Selection.collapsed(parentPath.child(step.nodeIndex, 1), node.upper!!.size),
            )

            node.allSlotsEmpty() -> spliceReplacement(state, parentPath, step.nodeIndex, emptyList(), cursorOffset = 0)
            else -> MathEditorEngine.applySelectionWithBlurNorm(state, Selection.collapsed(parentPath, step.nodeIndex))
        }

        3 -> MathEditorEngine.applySelectionWithBlurNorm(state, Selection.collapsed(parentPath.child(step.nodeIndex, 2), node.body.size))
        else -> state
    }

    private fun backspaceInSystem(
        state: EditorState,
        node: MathNode.SystemNode,
        parentPath: SlotPath,
        step: SlotStep,
        row: RowNode,
    ): EditorState = when {
        row.isEmpty && node.rows.size > 2 -> StructureOps.removeSystemRow(state)
        row.isEmpty && node.rows.size == 2 -> {
            val other = node.rows[1 - step.slotIndex]
            spliceReplacement(state, parentPath, step.nodeIndex, other.children, cursorOffset = other.size)
        }

        step.slotIndex > 0 -> {
            val prevRow = node.rows[step.slotIndex - 1]
            MathEditorEngine.applySelectionWithBlurNorm(
                state,
                Selection.collapsed(parentPath.child(step.nodeIndex, step.slotIndex - 1), prevRow.size),
            )
        }

        else -> MathEditorEngine.applySelectionWithBlurNorm(state, Selection.collapsed(parentPath, step.nodeIndex))
    }

    private fun backspaceInMatrix(
        state: EditorState,
        node: MathNode.MatrixNode,
        parentPath: SlotPath,
        step: SlotStep,
    ): EditorState {
        if (node.allSlotsEmpty()) {
            return spliceReplacement(state, parentPath, step.nodeIndex, emptyList(), cursorOffset = 0)
        }
        val r = node.rowOf(step.slotIndex)
        val c = node.colOf(step.slotIndex)
        if (node.rowCount > 1 && node.rows[r].all { it.isEmpty }) {
            return StructureOps.removeMatrixRow(state)
        }
        if (node.colCount > 1 && node.rows.all { it[c].isEmpty }) {
            return StructureOps.removeMatrixCol(state)
        }
        if (step.slotIndex > 0) {
            val prevSlot = node.slotAt(step.slotIndex - 1)
            return MathEditorEngine.applySelectionWithBlurNorm(
                state,
                Selection.collapsed(parentPath.child(step.nodeIndex, step.slotIndex - 1), prevSlot.size),
            )
        }
        return MathEditorEngine.applySelectionWithBlurNorm(state, Selection.collapsed(parentPath, step.nodeIndex))
    }

    fun spliceReplacement(
        state: EditorState,
        parentPath: SlotPath,
        nodeIndex: Int,
        replacement: List<MathNode>,
        cursorOffset: Int,
    ): EditorState {
        val newRoot = TreeOps.replaceRow(state.root, parentPath) { r ->
            val list = r.children.toMutableList()
            list.removeAt(nodeIndex)
            list.addAll(nodeIndex, replacement)
            RowNode(list.toList())
        }
        return MathEditorEngine.mutate(state, newRoot, Selection.collapsed(parentPath, nodeIndex + cursorOffset))
    }

    fun spliceGrouped(
        state: EditorState,
        parentPath: SlotPath,
        nodeIndex: Int,
        replacement: List<MathNode>,
        cursorAtEnd: Boolean,
    ): EditorState {
        val parentRow = TreeOps.rowAt(state.root, parentPath) ?: return state
        val hasTopLevelOp = replacement.any {
            it is MathNode.Token && (it.kind == TokenKind.OPERATOR || it.kind == TokenKind.RELATION)
        }
        val finalNodes = if (parentRow.size > 1 && hasTopLevelOp) {
            listOf(lparenToken()) + replacement + rparenToken()
        } else {
            replacement
        }
        val offset = if (cursorAtEnd) finalNodes.size else 0
        return spliceReplacement(state, parentPath, nodeIndex, finalNodes, cursorOffset = offset)
    }

    private fun deleteRange(state: EditorState, path: SlotPath, start: Int, end: Int): EditorState {
        val newRoot = TreeOps.replaceRow(state.root, path) { r ->
            val list = r.children.toMutableList()
            list.subList(start, end).clear()
            RowNode(list.toList())
        }
        return MathEditorEngine.mutate(state, newRoot, Selection.collapsed(path, start))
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
}
