package org.rustmath.editor.engine

import org.rustmath.editor.analysis.RowAnalyzer
import org.rustmath.editor.io.ProtocolSerializer
import org.rustmath.editor.io.TextToAstParser
import org.rustmath.editor.model.ContextCapabilities
import org.rustmath.editor.model.Cursor
import org.rustmath.editor.model.EditorState
import org.rustmath.editor.model.InputValidation
import org.rustmath.editor.model.MathNode
import org.rustmath.editor.model.RowNode
import org.rustmath.editor.model.Selection
import org.rustmath.editor.model.SlotPath
import org.rustmath.editor.model.TokenKind
import org.rustmath.editor.model.TreeOps
import org.rustmath.editor.model.UndoGroupKind
import org.rustmath.editor.model.digitToken
import org.rustmath.editor.model.opToken
import org.rustmath.editor.model.rparenToken

object MathEditorEngine {
    fun reduce(state: EditorState, command: EditorCommand): EditorState = when (command) {
        is EditorCommand.InsertDigit -> InsertOps.insertToken(
            state,
            MathNode.Token(TokenKind.DIGIT, command.digit.toString()),
            undoGroup = UndoGroupKind.DIGIT_RUN,
        )

        is EditorCommand.InsertDecimal -> InsertOps.insertDecimal(state)
        is EditorCommand.InsertVariable -> InsertOps.insertToken(
            state,
            MathNode.Token(TokenKind.VARIABLE, command.name),
            undoGroup = UndoGroupKind.LETTER_RUN,
        )
        is EditorCommand.InsertConstant -> InsertOps.insertToken(state, MathNode.Token(TokenKind.CONSTANT, command.symbol))
        is EditorCommand.InsertOperator -> SmartInputOps.insertOperator(state, normalizeOp(command.symbol))
        is EditorCommand.InsertRelation -> SmartInputOps.insertRelation(state, normalizeRel(command.symbol))
        is EditorCommand.InsertComma -> SmartInputOps.insertComma(state)

        is EditorCommand.InsertFraction -> InsertOps.insertFraction(state, linearOrigin = false)
        is EditorCommand.InsertFractionLinear -> InsertOps.insertFraction(state, linearOrigin = true)
        is EditorCommand.InsertMixedFraction -> InsertOps.insertMixedFraction(state)
        is EditorCommand.InsertSqrt -> TemplateInsertOps.insertRoot(state, degree = null, focusDegree = false)
        is EditorCommand.InsertCubeRoot -> TemplateInsertOps.insertRoot(state, degree = RowNode(listOf(digitToken('3'))), focusDegree = false)
        is EditorCommand.InsertNthRoot -> TemplateInsertOps.insertRoot(state, degree = RowNode(), focusDegree = true)
        is EditorCommand.InsertPower -> InsertOps.insertSup(state, presetExp = null, exitAfter = false, linearOrigin = false)
        is EditorCommand.InsertPowerLinear -> InsertOps.insertSup(state, presetExp = null, exitAfter = false, linearOrigin = true)
        is EditorCommand.InsertSquare -> InsertOps.insertSup(state, presetExp = RowNode(listOf(digitToken('2'))), exitAfter = true)
        is EditorCommand.InsertCube -> InsertOps.insertSup(state, presetExp = RowNode(listOf(digitToken('3'))), exitAfter = true)
        is EditorCommand.InsertReciprocal -> InsertOps.insertSup(
            state,
            presetExp = RowNode(listOf(opToken("−"), digitToken('1'))),
            exitAfter = true,
        )

        is EditorCommand.InsertParens -> InsertOps.insertParenOpen(state)
        is EditorCommand.InsertRightParen -> InsertOps.insertParenClose(state)
        is EditorCommand.InsertAbs -> TemplateInsertOps.insertAbs(state)
        is EditorCommand.InsertFunction -> TemplateInsertOps.insertFunction(state, command.name, command.argCount)
        is EditorCommand.InsertPostfixFunction -> InsertOps.insertPostfixFunction(state, command.name)
        is EditorCommand.InsertPostfix -> InsertOps.insertPostfix(state, command.symbol)
        is EditorCommand.InsertBinom -> TemplateInsertOps.insertBinom(state, command.kind)
        is EditorCommand.InsertExpE -> TemplateInsertOps.insertExpE(state)
        is EditorCommand.InsertLog2 -> TemplateInsertOps.insertLog2(state)
        is EditorCommand.InsertSystem -> TemplateInsertOps.insertSystem(state, command.rowCount)
        is EditorCommand.InsertDerivative -> TemplateInsertOps.insertDerivative(state)
        is EditorCommand.InsertNthDerivative -> TemplateInsertOps.insertNthDerivative(state)
        is EditorCommand.InsertLimit -> TemplateInsertOps.insertLimit(state, command.direction)
        is EditorCommand.InsertIntegral -> TemplateInsertOps.insertIntegral(state, command.definite)
        is EditorCommand.InsertSigma -> TemplateInsertOps.insertSigma(state)
        is EditorCommand.InsertMatrix2x2 -> TemplateInsertOps.insertMatrix2x2(state)
        is EditorCommand.InsertSubscript -> InsertOps.insertSubscript(state, linearOrigin = false)
        is EditorCommand.InsertSubscriptLinear -> InsertOps.insertSubscript(state, linearOrigin = true)
        is EditorCommand.SpaceKey -> SmartInputOps.handleSpaceKey(state)
        is EditorCommand.HardwareTypeChar -> HardwareInputOps.handleChar(state, command.ch)

        is EditorCommand.WrapWith -> InsertOps.wrapSelectionOrCurrent(state, command.kind)
        is EditorCommand.SlurpRight -> StructureOps.slurpRight(state)
        is EditorCommand.UnwrapCurrent -> StructureOps.unwrapCurrent(state)
        is EditorCommand.ConvertSqrtToNthRoot -> StructureOps.convertSqrtToNthRoot(state, command.defaultDegree)
        is EditorCommand.ConvertNthRootToSqrt -> StructureOps.convertNthRootToSqrt(state)
        is EditorCommand.ToggleRootDegree -> StructureOps.toggleRootDegree(state)
        is EditorCommand.ToggleIntegralBounds -> StructureOps.toggleIntegralBounds(state)
        is EditorCommand.SwapFraction -> StructureOps.swapFraction(state)
        is EditorCommand.AddSystemRow -> StructureOps.addSystemRow(state, command.target)
        is EditorCommand.RemoveSystemRow -> StructureOps.removeSystemRow(state)
        is EditorCommand.AddMatrixRow -> StructureOps.addMatrixRow(state, command.target)
        is EditorCommand.AddMatrixCol -> StructureOps.addMatrixCol(state, command.target)
        is EditorCommand.RemoveMatrixRow -> StructureOps.removeMatrixRow(state)
        is EditorCommand.RemoveMatrixCol -> StructureOps.removeMatrixCol(state)

        is EditorCommand.MoveLeft -> moveCollapsed(state, collapseToStart = true) { NavigationOps.moveLeft(state.root, it) }
        is EditorCommand.MoveRight -> {
            if (!state.hasSelection && NavigationOps.shouldMaterializeGhostCloseOnRight(state.root, state.cursor)) {
                InsertOps.insertToken(state, rparenToken())
            } else {
                moveCollapsed(state, collapseToStart = false) { NavigationOps.moveRight(state.root, it) }
            }
        }
        is EditorCommand.MoveUp -> moveCollapsed(state, collapseToStart = null) { NavigationOps.moveUp(state.root, it) }
        is EditorCommand.MoveDown -> moveCollapsed(state, collapseToStart = null) { NavigationOps.moveDown(state.root, it) }
        is EditorCommand.MoveToStart -> applySelectionWithBlurNorm(state, Selection.collapsed(Cursor(SlotPath(), 0)))
        is EditorCommand.MoveToEnd -> applySelectionWithBlurNorm(state, Selection.collapsed(Cursor(SlotPath(), state.root.size)))
        is EditorCommand.JumpNextSlot -> moveCollapsed(state, collapseToStart = null) { NavigationOps.jumpNextSlot(state.root, it) }
        is EditorCommand.TapSlot -> {
            val clamped = TreeOps.clampCursor(state.root, Cursor(command.path, command.index))
            applySelectionWithBlurNorm(state, Selection.collapsed(clamped))
        }

        is EditorCommand.SelectLeft -> extendSelection(state) { NavigationOps.moveLeft(state.root, it) }
        is EditorCommand.SelectRight -> extendSelection(state) { NavigationOps.moveRight(state.root, it) }
        is EditorCommand.ExpandSelection -> applySelectionWithBlurNorm(state, SelectionOps.expandSelection(state.root, state.selection))
        is EditorCommand.ShrinkSelection -> applySelectionWithBlurNorm(state, SelectionOps.shrinkSelection(state.root, state.selection))
        is EditorCommand.SelectSlot -> applySelectionWithBlurNorm(state, SelectionOps.selectCurrentSlot(state.root, state.selection))
        is EditorCommand.SelectAll -> applySelectionWithBlurNorm(state, Selection.range(SlotPath(), 0, state.root.size))
        is EditorCommand.SetBalancedSelection -> applySelectionWithBlurNorm(
            state,
            SelectionOps.balancedSelection(state.root, command.anchor, command.focus),
        )

        is EditorCommand.ClearSelection -> applySelectionWithBlurNorm(state, Selection.collapsed(state.cursor))

        is EditorCommand.MoveRange -> MoveRangeOps.moveRange(state, command.from, command.to)
        is EditorCommand.Cut -> cutSelection(state)
        is EditorCommand.Copy -> copySelection(state)
        is EditorCommand.Paste -> pasteClipboard(state)
        is EditorCommand.PasteText -> pasteText(state, command.text)
        is EditorCommand.LoadAst -> mutate(state, command.root, Selection.collapsed(SlotPath(), command.root.size))

        is EditorCommand.Backspace -> DeleteOps.backspace(state)
        is EditorCommand.DeleteForward -> DeleteOps.deleteForward(state)
        is EditorCommand.ClearAll -> {
            if (state.isEmpty) state else mutate(state, RowNode(), Selection.collapsed(SlotPath(), 0))
        }

        is EditorCommand.Undo -> undo(state)
        is EditorCommand.Redo -> redo(state)
    }

    fun validate(state: EditorState): InputValidation = ProtocolSerializer.validate(state.root)

    fun capabilities(state: EditorState): ContextCapabilities = StructureOps.capabilities(state)

    internal fun mutate(
        state: EditorState,
        newRoot: RowNode,
        newSelection: Selection,
        clipboard: List<MathNode>? = state.clipboard,
        linearSlotPath: SlotPath? = state.linearSlotPath,
        swallowNextOpenParen: Boolean = false,
        hardwareParenExitPath: SlotPath? = state.hardwareParenExitPath,
        undoGroup: UndoGroupKind = UndoGroupKind.NONE,
    ): EditorState {
        val normalizedRoot = OptionalSlotNormalizer.normalizeOnBlur(newRoot, newSelection)
        val clampedSel = clampSelection(normalizedRoot, newSelection)
        val nextLinear = preserveSlotIfInside(normalizedRoot, linearSlotPath, clampedSel, isLinearSlot = true)
        val nextHwExit = preserveSlotIfInside(normalizedRoot, hardwareParenExitPath, clampedSel, isLinearSlot = false)
        if (normalizedRoot == state.root && clampedSel == state.selection &&
            clipboard == state.clipboard && nextLinear == state.linearSlotPath &&
            swallowNextOpenParen == state.swallowNextOpenParen && nextHwExit == state.hardwareParenExitPath
        ) {
            return state
        }
        val rootChanged = normalizedRoot != state.root
        val canCoalesce = rootChanged &&
            undoGroup != UndoGroupKind.NONE &&
            state.undoStack.isNotEmpty() &&
            !state.hasSelection &&
            clampedSel.isCollapsed &&
            state.lastUndoGroup == undoGroup &&
            state.lastUndoPath == clampedSel.focus.path &&
            state.lastUndoIndex == clampedSel.focus.index - 1
        val nextUndo = when {
            !rootChanged -> state.undoStack
            canCoalesce -> state.undoStack
            else -> (state.undoStack + state.snapshot()).takeLast(EditorState.MAX_UNDO_DEPTH)
        }
        val nextGroup = if (rootChanged && clampedSel.isCollapsed) undoGroup else UndoGroupKind.NONE
        val nextGroupPath = if (nextGroup != UndoGroupKind.NONE) clampedSel.focus.path else null
        val nextGroupIdx = if (nextGroup != UndoGroupKind.NONE) clampedSel.focus.index else -1
        return state.copy(
            root = normalizedRoot,
            selection = clampedSel,
            undoStack = nextUndo,
            redoStack = if (rootChanged) emptyList() else state.redoStack,
            clipboard = clipboard,
            linearSlotPath = nextLinear,
            swallowNextOpenParen = swallowNextOpenParen,
            hardwareParenExitPath = nextHwExit,
            lastUndoGroup = nextGroup,
            lastUndoPath = nextGroupPath,
            lastUndoIndex = nextGroupIdx,
        )
    }

    internal fun applySelectionWithBlurNorm(
        state: EditorState,
        nextSelection: Selection,
        swallowNextOpenParen: Boolean = false,
        hardwareParenExitPath: SlotPath? = state.hardwareParenExitPath,
    ): EditorState {
        // Optional-slot blur normalization collapses empty unvisited optional slots without recording undo.
        val normalizedRoot = OptionalSlotNormalizer.normalizeOnBlur(state.root, nextSelection)
        val clamped = clampSelection(normalizedRoot, nextSelection)
        return state.copy(
            root = normalizedRoot,
            selection = clamped,
            linearSlotPath = preserveSlotIfInside(normalizedRoot, state.linearSlotPath, clamped, isLinearSlot = true),
            swallowNextOpenParen = swallowNextOpenParen,
            hardwareParenExitPath = preserveSlotIfInside(normalizedRoot, hardwareParenExitPath, clamped, isLinearSlot = false),
            lastUndoGroup = UndoGroupKind.NONE,
            lastUndoPath = null,
            lastUndoIndex = -1,
        )
    }

    private fun preserveSlotIfInside(
        root: RowNode,
        slotPath: SlotPath?,
        sel: Selection,
        isLinearSlot: Boolean,
    ): SlotPath? {
        if (slotPath == null || !sel.isCollapsed || !slotPath.isPrefixOf(sel.focus.path)) return null
        val step = slotPath.lastStep() ?: return null
        val parentPath = slotPath.parent() ?: return null
        val container = TreeOps.rowAt(root, parentPath)?.children?.getOrNull(step.nodeIndex) ?: return null
        val validContainer = if (isLinearSlot) {
            (container is MathNode.Sup && step.slotIndex == 0) ||
                (container is MathNode.Sub && step.slotIndex == 0) ||
                (container is MathNode.Fraction && step.slotIndex == 1) ||
                (container is MathNode.MixedFraction && step.slotIndex == 2)
        } else {
            container is MathNode.Root && step.slotIndex == 1
        }
        return if (validContainer) slotPath else null
    }

    private fun moveCollapsed(
        state: EditorState,
        collapseToStart: Boolean?,
        step: (Cursor) -> Cursor,
    ): EditorState {
        val range = TreeOps.normalizeSelection(state.root, state.selection)
        val next = if (!range.isEmpty && collapseToStart != null) {
            Cursor(range.path, if (collapseToStart) range.start else range.end)
        } else {
            step(state.cursor)
        }
        return applySelectionWithBlurNorm(state, Selection.collapsed(next))
    }

    private fun extendSelection(state: EditorState, step: (Cursor) -> Cursor): EditorState {
        val nextFocus = step(state.cursor)
        return applySelectionWithBlurNorm(state, Selection(anchor = state.selection.anchor, focus = nextFocus))
    }

    private fun cutSelection(state: EditorState): EditorState {
        val range = TreeOps.normalizeSelection(state.root, state.selection)
        if (range.isEmpty) return state
        val row = TreeOps.rowAt(state.root, range.path) ?: return state
        val copied = row.children.subList(range.start, range.end).toList()
        val newRoot = TreeOps.replaceRow(state.root, range.path) { r ->
            val list = r.children.toMutableList()
            list.subList(range.start, range.end).clear()
            RowNode(list.toList())
        }
        return mutate(state, newRoot, Selection.collapsed(range.path, range.start), clipboard = copied)
    }

    private fun copySelection(state: EditorState): EditorState {
        val nodes = TreeOps.selectedNodes(state.root, state.selection)
        if (nodes.isEmpty()) return state
        return state.copy(clipboard = nodes)
    }

    private fun pasteClipboard(state: EditorState): EditorState {
        val nodes = state.clipboard
        if (nodes.isNullOrEmpty()) return state
        return insertNodesAtSelection(state, nodes)
    }

    private fun pasteText(state: EditorState, text: String): EditorState {
        val parsed = TextToAstParser.parse(text)
        if (parsed.isEmpty) return state
        return insertNodesAtSelection(state, parsed.children)
    }

    private fun insertNodesAtSelection(state: EditorState, nodes: List<MathNode>): EditorState {
        val range = TreeOps.normalizeSelection(state.root, state.selection)
        val newRoot = TreeOps.replaceRow(state.root, range.path) { r ->
            val list = r.children.toMutableList()
            list.subList(range.start, range.end).clear()
            list.addAll(range.start, nodes)
            RowNode(list.toList())
        }
        return mutate(state, newRoot, Selection.collapsed(range.path, range.start + nodes.size))
    }

    private fun undo(state: EditorState): EditorState {
        val prev = state.undoStack.lastOrNull() ?: return state
        val remainingUndo = state.undoStack.dropLast(1)
        val nextRedo = (state.redoStack + state.snapshot()).takeLast(EditorState.MAX_UNDO_DEPTH)
        return state.copy(
            root = prev.root,
            selection = clampSelection(prev.root, prev.selection),
            undoStack = remainingUndo,
            redoStack = nextRedo,
            linearSlotPath = null,
            swallowNextOpenParen = false,
            hardwareParenExitPath = null,
            lastUndoGroup = UndoGroupKind.NONE,
            lastUndoPath = null,
            lastUndoIndex = -1,
        )
    }

    private fun redo(state: EditorState): EditorState {
        val next = state.redoStack.lastOrNull() ?: return state
        val remainingRedo = state.redoStack.dropLast(1)
        val nextUndo = (state.undoStack + state.snapshot()).takeLast(EditorState.MAX_UNDO_DEPTH)
        return state.copy(
            root = next.root,
            selection = clampSelection(next.root, next.selection),
            undoStack = nextUndo,
            redoStack = remainingRedo,
            linearSlotPath = null,
            swallowNextOpenParen = false,
            hardwareParenExitPath = null,
            lastUndoGroup = UndoGroupKind.NONE,
            lastUndoPath = null,
            lastUndoIndex = -1,
        )
    }

    private fun clampSelection(root: RowNode, selection: Selection): Selection {
        val anchor = TreeOps.clampCursor(root, selection.anchor)
        val focus = TreeOps.clampCursor(root, selection.focus)
        if (anchor != focus) return Selection(anchor = anchor, focus = focus)
        val row = TreeOps.rowAt(root, focus.path) ?: return Selection.collapsed(focus)
        val forbidden = RowAnalyzer.analyze(row).forbiddenCaretIndices
        if (focus.index !in forbidden) return Selection.collapsed(focus)
        // Never allow a collapsed caret to park in the forbidden dead zone between a prefix head and `(`.
        var snapped = focus.index
        while (snapped in forbidden && snapped < row.size) snapped++
        if (snapped in forbidden) {
            snapped = focus.index
            while (snapped in forbidden && snapped > 0) snapped--
        }
        return Selection.collapsed(focus.path, snapped)
    }

    private fun normalizeOp(symbol: String): String = when (symbol) {
        "-" -> "−"
        "*" -> "·"
        else -> symbol
    }

    private fun normalizeRel(symbol: String): String = when (symbol) {
        "<=" -> "≤"
        ">=" -> "≥"
        "!=" -> "≠"
        else -> symbol
    }
}
