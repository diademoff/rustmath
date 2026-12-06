package org.rustmath.editor.engine

import org.rustmath.editor.io.ProtocolSerializer
import org.rustmath.editor.io.TextToAstParser
import org.rustmath.editor.model.ContextCapabilities
import org.rustmath.editor.model.Cursor
import org.rustmath.editor.model.EditorSnapshot
import org.rustmath.editor.model.EditorState
import org.rustmath.editor.model.InputValidation
import org.rustmath.editor.model.LimitDirection
import org.rustmath.editor.model.MathNode
import org.rustmath.editor.model.RowNode
import org.rustmath.editor.model.Selection
import org.rustmath.editor.model.SlotPath
import org.rustmath.editor.model.TokenKind
import org.rustmath.editor.model.TreeOps
import org.rustmath.editor.model.allSlotsEmpty
import org.rustmath.editor.model.digitToken
import org.rustmath.editor.model.isRelationToken
import org.rustmath.editor.model.opToken
import org.rustmath.editor.model.varToken

enum class WrapKind {
    FRACTION,
    SQRT,
    CUBE_ROOT,
    NTH_ROOT,
    POWER,
    SQUARE,
    CUBE,
    RECIPROCAL,
    PARENS,
    ABS,
    NEGATE,
    LN,
    LOG10,
    LOG_BASE,
    SIN,
    COS,
    TAN,
}

sealed interface EditorCommand {
    data class InsertDigit(val digit: Char) : EditorCommand
    data object InsertDecimal : EditorCommand
    data class InsertVariable(val name: String) : EditorCommand
    data class InsertConstant(val symbol: String) : EditorCommand
    data class InsertOperator(val symbol: String) : EditorCommand
    data class InsertRelation(val symbol: String) : EditorCommand
    data object InsertComma : EditorCommand

    data object InsertFraction : EditorCommand
    data object InsertSqrt : EditorCommand
    data object InsertCubeRoot : EditorCommand
    data object InsertNthRoot : EditorCommand
    data object InsertPower : EditorCommand
    data object InsertSquare : EditorCommand
    data object InsertCube : EditorCommand
    data object InsertReciprocal : EditorCommand
    data object InsertParens : EditorCommand
    data object InsertRightParen : EditorCommand
    data object InsertAbs : EditorCommand
    data class InsertFunction(val name: String, val argCount: Int = 1) : EditorCommand
    data class InsertPostfixFunction(val name: String) : EditorCommand
    data object InsertExpE : EditorCommand
    data object InsertLog2 : EditorCommand
    data class InsertSystem(val rowCount: Int = 2) : EditorCommand
    data object InsertDerivative : EditorCommand
    data object InsertNthDerivative : EditorCommand
    data class InsertLimit(val direction: LimitDirection = LimitDirection.BOTH) : EditorCommand
    data class InsertIntegral(val definite: Boolean = false) : EditorCommand
    data object InsertSigma : EditorCommand
    data object InsertMatrix2x2 : EditorCommand
    data object InsertSubscript : EditorCommand

    data class WrapWith(val kind: WrapKind) : EditorCommand
    data object SlurpRight : EditorCommand
    data object UnwrapCurrent : EditorCommand
    data class ConvertSqrtToNthRoot(val defaultDegree: String = "3") : EditorCommand
    data object ConvertNthRootToSqrt : EditorCommand
    data object SwapFraction : EditorCommand
    data object AddSystemRow : EditorCommand
    data object RemoveSystemRow : EditorCommand

    data object MoveLeft : EditorCommand
    data object MoveRight : EditorCommand
    data object MoveUp : EditorCommand
    data object MoveDown : EditorCommand
    data object MoveToStart : EditorCommand
    data object MoveToEnd : EditorCommand
    data object JumpNextSlot : EditorCommand
    data class TapSlot(val path: SlotPath, val index: Int) : EditorCommand

    data object SelectLeft : EditorCommand
    data object SelectRight : EditorCommand
    data object ExpandSelection : EditorCommand
    data object ShrinkSelection : EditorCommand
    data object SelectSlot : EditorCommand
    data object ClearSelection : EditorCommand

    data object Cut : EditorCommand
    data object Copy : EditorCommand
    data object Paste : EditorCommand
    data class PasteText(val text: String) : EditorCommand
    data class LoadAst(val root: RowNode) : EditorCommand

    data object Backspace : EditorCommand
    data object DeleteForward : EditorCommand
    data object ClearAll : EditorCommand
    data object Undo : EditorCommand
    data object Redo : EditorCommand
}

object MathEditorEngine {
    fun reduce(state: EditorState, command: EditorCommand): EditorState = when (command) {
        is EditorCommand.InsertDigit -> insertToken(state, MathNode.Token(TokenKind.DIGIT, command.digit.toString()))
        is EditorCommand.InsertDecimal -> insertDecimal(state)
        is EditorCommand.InsertVariable -> insertToken(state, MathNode.Token(TokenKind.VARIABLE, command.name))
        is EditorCommand.InsertConstant -> insertToken(state, MathNode.Token(TokenKind.CONSTANT, command.symbol))
        is EditorCommand.InsertOperator -> insertToken(state, MathNode.Token(TokenKind.OPERATOR, normalizeOp(command.symbol)))
        is EditorCommand.InsertRelation -> insertToken(state, MathNode.Token(TokenKind.RELATION, normalizeRel(command.symbol)))
        is EditorCommand.InsertComma -> insertToken(state, MathNode.Token(TokenKind.COMMA, ","))

        is EditorCommand.InsertFraction -> insertFraction(state)
        is EditorCommand.InsertSqrt -> insertOrWrapUnary(state, WrapKind.SQRT)
        is EditorCommand.InsertCubeRoot -> insertOrWrapUnary(state, WrapKind.CUBE_ROOT)
        is EditorCommand.InsertNthRoot -> insertOrWrapUnary(state, WrapKind.NTH_ROOT)
        is EditorCommand.InsertPower -> insertPower(state, presetExp = null, exitAfter = false)
        is EditorCommand.InsertSquare -> insertPower(state, presetExp = RowNode(listOf(digitToken('2'))), exitAfter = true)
        is EditorCommand.InsertCube -> insertPower(state, presetExp = RowNode(listOf(digitToken('3'))), exitAfter = true)
        is EditorCommand.InsertReciprocal -> insertPower(
            state,
            presetExp = RowNode(listOf(opToken("−"), digitToken('1'))),
            exitAfter = true,
        )

        is EditorCommand.InsertParens -> insertOrWrapUnary(state, WrapKind.PARENS)
        is EditorCommand.InsertRightParen -> handleRightParen(state)
        is EditorCommand.InsertAbs -> insertOrWrapUnary(state, WrapKind.ABS)
        is EditorCommand.InsertFunction -> insertFunction(state, command.name, command.argCount)
        is EditorCommand.InsertPostfixFunction -> insertPostfixFunction(state, command.name)
        is EditorCommand.InsertExpE -> insertExpE(state)
        is EditorCommand.InsertLog2 -> insertLog2(state)
        is EditorCommand.InsertSystem -> insertSystem(state, command.rowCount)
        is EditorCommand.InsertDerivative -> insertDerivative(state)
        is EditorCommand.InsertNthDerivative -> insertNthDerivative(state)
        is EditorCommand.InsertLimit -> insertLimit(state, command.direction)
        is EditorCommand.InsertIntegral -> insertIntegral(state, command.definite)
        is EditorCommand.InsertSigma -> insertSigma(state)
        is EditorCommand.InsertMatrix2x2 -> insertMatrix2x2(state)
        is EditorCommand.InsertSubscript -> insertSubscript(state)

        is EditorCommand.WrapWith -> wrapSelectionOrCurrent(state, command.kind)
        is EditorCommand.SlurpRight -> slurpRight(state)
        is EditorCommand.UnwrapCurrent -> unwrapCurrent(state)
        is EditorCommand.ConvertSqrtToNthRoot -> convertSqrtToNthRoot(state, command.defaultDegree)
        is EditorCommand.ConvertNthRootToSqrt -> convertNthRootToSqrt(state)
        is EditorCommand.SwapFraction -> swapFraction(state)
        is EditorCommand.AddSystemRow -> addSystemRow(state)
        is EditorCommand.RemoveSystemRow -> removeSystemRow(state)

        is EditorCommand.MoveLeft -> moveCollapsed(state, collapseToStart = true) { NavigationOps.moveLeft(state.root, it) }
        is EditorCommand.MoveRight -> moveCollapsed(state, collapseToStart = false) { NavigationOps.moveRight(state.root, it) }
        is EditorCommand.MoveUp -> moveCollapsed(state, collapseToStart = null) { NavigationOps.moveUp(state.root, it) }
        is EditorCommand.MoveDown -> moveCollapsed(state, collapseToStart = null) { NavigationOps.moveDown(state.root, it) }
        is EditorCommand.MoveToStart -> state.copy(selection = Selection.collapsed(Cursor(SlotPath(), 0)))
        is EditorCommand.MoveToEnd -> state.copy(selection = Selection.collapsed(Cursor(SlotPath(), state.root.size)))
        is EditorCommand.JumpNextSlot -> moveCollapsed(state, collapseToStart = null) { NavigationOps.jumpNextSlot(state.root, it) }
        is EditorCommand.TapSlot -> {
            val clamped = TreeOps.clampCursor(state.root, Cursor(command.path, command.index))
            state.copy(selection = Selection.collapsed(clamped))
        }

        is EditorCommand.SelectLeft -> extendSelection(state) { NavigationOps.moveLeft(state.root, it) }
        is EditorCommand.SelectRight -> extendSelection(state) { NavigationOps.moveRight(state.root, it) }
        is EditorCommand.ExpandSelection -> state.copy(selection = SelectionOps.expandSelection(state.root, state.selection))
        is EditorCommand.ShrinkSelection -> state.copy(selection = SelectionOps.shrinkSelection(state.root, state.selection))
        is EditorCommand.SelectSlot -> state.copy(selection = SelectionOps.selectCurrentSlot(state.root, state.selection))
        is EditorCommand.ClearSelection -> state.copy(selection = Selection.collapsed(state.cursor))

        is EditorCommand.Cut -> cutSelection(state)
        is EditorCommand.Copy -> copySelection(state)
        is EditorCommand.Paste -> pasteClipboard(state)
        is EditorCommand.PasteText -> pasteText(state, command.text)
        is EditorCommand.LoadAst -> mutate(state, command.root, Selection.collapsed(SlotPath(), command.root.size))

        is EditorCommand.Backspace -> backspace(state)
        is EditorCommand.DeleteForward -> deleteForward(state)
        is EditorCommand.ClearAll -> {
            if (state.isEmpty) state else mutate(state, RowNode(), Selection.collapsed(SlotPath(), 0))
        }

        is EditorCommand.Undo -> undo(state)
        is EditorCommand.Redo -> redo(state)
    }

    fun validate(state: EditorState): InputValidation = ProtocolSerializer.validate(state.root)

    fun capabilities(state: EditorState): ContextCapabilities {
        val range = TreeOps.normalizeSelection(state.root, state.selection)
        val enclosing = findEnclosingNode(state.root, range.path)
        val enclosingFrac = findEnclosingOfType<MathNode.Fraction>(state.root, range.path)
        val enclosingSqrt = findEnclosingOfType<MathNode.Sqrt>(state.root, range.path)
        val enclosingNth = findEnclosingOfType<MathNode.NthRoot>(state.root, range.path)
        val enclosingSys = findEnclosingOfType<MathNode.SystemNode>(state.root, range.path)
        val expanded = SelectionOps.expandSelection(state.root, state.selection)

        val canUnwrapEnclosing = when (val enc = enclosing?.first) {
            null, is MathNode.SystemNode -> false
            is MathNode.Fraction -> enc.num.isEmpty || enc.den.isEmpty
            else -> true
        }

        return ContextCapabilities(
            canExpandSelection = !state.isEmpty && expanded != state.selection,
            canShrinkSelection = !range.isEmpty,
            hasSelection = !range.isEmpty,
            canSlurpRight = canSlurpRightNow(state),
            canUnwrap = canUnwrapEnclosing,
            canConvertSqrtToNthRoot = enclosingSqrt != null,
            canConvertNthRootToSqrt = enclosingNth != null,
            canSwapFraction = enclosingFrac != null,
            insideSystem = enclosingSys != null,
            canRemoveSystemRow = enclosingSys != null && enclosingSys.first.rows.size > 2,
            canCutOrCopy = !range.isEmpty,
            canPaste = !state.clipboard.isNullOrEmpty(),
            canUndo = state.canUndo,
            canRedo = state.canRedo,
        )
    }

    private fun mutate(
        state: EditorState,
        newRoot: RowNode,
        newSelection: Selection,
        clipboard: List<MathNode>? = state.clipboard,
    ): EditorState {
        val clampedSel = Selection(
            anchor = TreeOps.clampCursor(newRoot, newSelection.anchor),
            focus = TreeOps.clampCursor(newRoot, newSelection.focus),
        )
        if (newRoot == state.root && clampedSel == state.selection && clipboard == state.clipboard) {
            return state
        }
        val nextUndo = if (newRoot != state.root) {
            (state.undoStack + state.snapshot()).takeLast(EditorState.MAX_UNDO_DEPTH)
        } else {
            state.undoStack
        }
        return state.copy(
            root = newRoot,
            selection = clampedSel,
            undoStack = nextUndo,
            redoStack = if (newRoot != state.root) emptyList() else state.redoStack,
            clipboard = clipboard,
        )
    }

    private fun insertToken(state: EditorState, token: MathNode.Token): EditorState {
        val range = TreeOps.normalizeSelection(state.root, state.selection)
        val newRoot = TreeOps.replaceRow(state.root, range.path) { row ->
            val list = row.children.toMutableList()
            list.subList(range.start, range.end).clear()
            list.add(range.start, token)
            RowNode(list)
        }
        return mutate(state, newRoot, Selection.collapsed(range.path, range.start + 1))
    }

    private fun insertDecimal(state: EditorState): EditorState {
        val range = TreeOps.normalizeSelection(state.root, state.selection)
        val row = TreeOps.rowAt(state.root, range.path) ?: return state
        // Prevent duplicate decimal point anywhere in the contiguous numeric literal (left and right).
        if (hasDecimalInAdjacentDigits(row, range.start, range.end)) return state
        return insertToken(state, MathNode.Token(TokenKind.DECIMAL, "."))
    }

    private fun hasDecimalInAdjacentDigits(row: RowNode, leftEdge: Int, rightEdge: Int): Boolean {
        var i = leftEdge - 1
        while (i >= 0) {
            val t = row.children[i] as? MathNode.Token ?: break
            if (t.kind == TokenKind.DECIMAL) return true
            if (t.kind != TokenKind.DIGIT) break
            i--
        }
        var j = rightEdge
        while (j < row.size) {
            val t = row.children[j] as? MathNode.Token ?: break
            if (t.kind == TokenKind.DECIMAL) return true
            if (t.kind != TokenKind.DIGIT) break
            j++
        }
        return false
    }

    private fun insertFraction(state: EditorState): EditorState {
        val range = TreeOps.normalizeSelection(state.root, state.selection)
        val row = TreeOps.rowAt(state.root, range.path) ?: return state

        if (!range.isEmpty) {
            val selected = unwrapIfSingleParens(row.children.subList(range.start, range.end))
            val frac = MathNode.Fraction(num = RowNode(selected), den = RowNode())
            val newRoot = TreeOps.replaceRow(state.root, range.path) { r ->
                val list = r.children.toMutableList()
                list.subList(range.start, range.end).clear()
                list.add(range.start, frac)
                RowNode(list)
            }
            return mutate(state, newRoot, Selection.collapsed(range.path.child(range.start, 1), 0))
        }

        val capturedBounds = SelectionOps.precedingTermBounds(row, range.start)
        if (capturedBounds != null) {
            val (cStart, cEnd) = capturedBounds
            val captured = unwrapIfSingleParens(row.children.subList(cStart, cEnd))
            val frac = MathNode.Fraction(num = RowNode(captured), den = RowNode())
            val newRoot = TreeOps.replaceRow(state.root, range.path) { r ->
                val list = r.children.toMutableList()
                list.subList(cStart, cEnd).clear()
                list.add(cStart, frac)
                RowNode(list)
            }
            return mutate(state, newRoot, Selection.collapsed(range.path.child(cStart, 1), 0))
        }

        val frac = MathNode.Fraction()
        val newRoot = TreeOps.replaceRow(state.root, range.path) { r ->
            val list = r.children.toMutableList()
            list.add(range.start, frac)
            RowNode(list)
        }
        return mutate(state, newRoot, Selection.collapsed(range.path.child(range.start, 0), 0))
    }

    private fun insertPower(state: EditorState, presetExp: RowNode?, exitAfter: Boolean): EditorState {
        val range = TreeOps.normalizeSelection(state.root, state.selection)
        val row = TreeOps.rowAt(state.root, range.path) ?: return state

        val (replaceStart, replaceEnd, baseNodes) = if (!range.isEmpty) {
            Triple(range.start, range.end, row.children.subList(range.start, range.end).toList())
        } else {
            val atom = SelectionOps.precedingAtomBounds(row, range.start)
            if (atom != null) {
                Triple(atom.first, atom.second, row.children.subList(atom.first, atom.second).toList())
            } else {
                Triple(range.start, range.start, emptyList())
            }
        }

        val expRow = presetExp ?: RowNode()
        val power = MathNode.Power(base = RowNode(baseNodes), exp = expRow)
        val newRoot = TreeOps.replaceRow(state.root, range.path) { r ->
            val list = r.children.toMutableList()
            list.subList(replaceStart, replaceEnd).clear()
            list.add(replaceStart, power)
            RowNode(list)
        }

        val nextSelection = when {
            baseNodes.isEmpty() -> Selection.collapsed(range.path.child(replaceStart, 0), 0)
            exitAfter -> Selection.collapsed(range.path, replaceStart + 1)
            else -> Selection.collapsed(range.path.child(replaceStart, 1), expRow.size)
        }
        return mutate(state, newRoot, nextSelection)
    }

    private fun insertOrWrapUnary(state: EditorState, kind: WrapKind): EditorState {
        val range = TreeOps.normalizeSelection(state.root, state.selection)
        val row = TreeOps.rowAt(state.root, range.path) ?: return state
        val inner = if (!range.isEmpty) RowNode(row.children.subList(range.start, range.end).toList()) else RowNode()

        val (node, focusSlotIdx, focusIndex) = when (kind) {
            WrapKind.SQRT -> Triple(MathNode.Sqrt(inner), 0, inner.size)
            WrapKind.CUBE_ROOT -> Triple(
                MathNode.NthRoot(degree = RowNode(listOf(digitToken('3'))), radicand = inner),
                1,
                inner.size,
            )

            WrapKind.NTH_ROOT -> Triple(
                MathNode.NthRoot(degree = RowNode(), radicand = inner),
                0, // Focus degree so user immediately enters `n`, then `Right` or `Down` goes to radicand
                0,
            )

            WrapKind.PARENS -> Triple(MathNode.Parens(inner), 0, inner.size)
            WrapKind.ABS -> Triple(MathNode.Abs(inner), 0, inner.size)
            else -> return wrapSelectionOrCurrent(state, kind)
        }

        val newRoot = TreeOps.replaceRow(state.root, range.path) { r ->
            val list = r.children.toMutableList()
            list.subList(range.start, range.end).clear()
            list.add(range.start, node)
            RowNode(list)
        }
        val nextSelection = if (!range.isEmpty && kind != WrapKind.NTH_ROOT) {
            Selection.collapsed(range.path, range.start + 1)
        } else {
            Selection.collapsed(range.path.child(range.start, focusSlotIdx), focusIndex)
        }
        return mutate(state, newRoot, nextSelection)
    }

    private fun handleRightParen(state: EditorState): EditorState {
        val cursor = state.cursor
        val row = TreeOps.rowAt(state.root, cursor.path) ?: return state
        if (!state.hasSelection) {
            val emptyParensIdx = findNearestEmptyParensIndex(row, cursor.index)
            if (emptyParensIdx != null) {
                val absorbed = row.children.subList(emptyParensIdx + 1, cursor.index).toList()
                val newRoot = TreeOps.replaceRow(state.root, cursor.path) { r ->
                    val list = r.children.toMutableList()
                    list[emptyParensIdx] = MathNode.Parens(RowNode(absorbed))
                    list.subList(emptyParensIdx + 1, cursor.index).clear()
                    RowNode(list)
                }
                return mutate(state, newRoot, Selection.collapsed(cursor.path, emptyParensIdx + 1))
            }
        }
        val parent = TreeOps.parentNodeAt(state.root, cursor.path)
        if (parent != null && parent.first is MathNode.Parens) {
            val parentPath = cursor.path.parent() ?: SlotPath()
            return state.copy(selection = Selection.collapsed(parentPath, parent.second.nodeIndex + 1))
        }
        // Outside parens with no unmatched empty opener: no-op instead of moving or wrapping.
        return state
    }

    private fun findNearestEmptyParensIndex(row: RowNode, cursorIndex: Int): Int? {
        for (i in (cursorIndex - 1) downTo 0) {
            val node = row.children[i]
            if (node.isRelationToken()) return null
            if (node is MathNode.Parens && node.inner.isEmpty) {
                return if (i + 1 < cursorIndex) i else null
            }
        }
        return null
    }

    private fun insertFunction(state: EditorState, name: String, argCount: Int): EditorState {
        val range = TreeOps.normalizeSelection(state.root, state.selection)
        val row = TreeOps.rowAt(state.root, range.path) ?: return state
        val selected = if (!range.isEmpty) RowNode(row.children.subList(range.start, range.end).toList()) else RowNode()
        val isCustomLog = name == "log" && argCount == 2
        val args = if (isCustomLog) {
            // Slot 0 = base (left), slot 1 = argument (right) matching visual reading order.
            listOf(RowNode(), selected)
        } else {
            List(argCount.coerceAtLeast(1)) { idx -> if (idx == 0) selected else RowNode() }
        }
        val node = MathNode.FuncCall(name, args)
        val newRoot = TreeOps.replaceRow(state.root, range.path) { r ->
            val list = r.children.toMutableList()
            list.subList(range.start, range.end).clear()
            list.add(range.start, node)
            RowNode(list)
        }
        val focusSlot = when {
            isCustomLog -> 0
            !range.isEmpty && argCount > 1 -> 1
            else -> 0
        }
        val nextSel = if (!range.isEmpty && argCount == 1) {
            Selection.collapsed(range.path, range.start + 1)
        } else {
            Selection.collapsed(range.path.child(range.start, focusSlot), 0)
        }
        return mutate(state, newRoot, nextSel)
    }

    private fun insertPostfixFunction(state: EditorState, name: String): EditorState {
        val range = TreeOps.normalizeSelection(state.root, state.selection)
        val row = TreeOps.rowAt(state.root, range.path) ?: return state
        if (!range.isEmpty) {
            return insertFunction(state, name, 1)
        }
        val atomBounds = SelectionOps.precedingAtomBounds(row, range.start)
        if (atomBounds != null) {
            val (aStart, aEnd) = atomBounds
            val arg = RowNode(row.children.subList(aStart, aEnd).toList())
            val node = MathNode.FuncCall(name, listOf(arg))
            val newRoot = TreeOps.replaceRow(state.root, range.path) { r ->
                val list = r.children.toMutableList()
                list.subList(aStart, aEnd).clear()
                list.add(aStart, node)
                RowNode(list)
            }
            return mutate(state, newRoot, Selection.collapsed(range.path, aStart + 1))
        }
        return insertFunction(state, name, 1)
    }

    private fun insertExpE(state: EditorState): EditorState {
        val range = TreeOps.normalizeSelection(state.root, state.selection)
        val row = TreeOps.rowAt(state.root, range.path) ?: return state
        val expRow = if (!range.isEmpty) RowNode(row.children.subList(range.start, range.end).toList()) else RowNode()
        val node = MathNode.Power(
            base = RowNode(listOf(MathNode.Token(TokenKind.CONSTANT, "e"))),
            exp = expRow,
        )
        val newRoot = TreeOps.replaceRow(state.root, range.path) { r ->
            val list = r.children.toMutableList()
            list.subList(range.start, range.end).clear()
            list.add(range.start, node)
            RowNode(list)
        }
        val nextSel = if (!range.isEmpty) {
            Selection.collapsed(range.path, range.start + 1)
        } else {
            Selection.collapsed(range.path.child(range.start, 1), 0)
        }
        return mutate(state, newRoot, nextSel)
    }

    private fun insertLog2(state: EditorState): EditorState {
        val range = TreeOps.normalizeSelection(state.root, state.selection)
        val row = TreeOps.rowAt(state.root, range.path) ?: return state
        val argRow = if (!range.isEmpty) RowNode(row.children.subList(range.start, range.end).toList()) else RowNode()
        val node = MathNode.FuncCall("log", listOf(RowNode(listOf(digitToken('2'))), argRow))
        val newRoot = TreeOps.replaceRow(state.root, range.path) { r ->
            val list = r.children.toMutableList()
            list.subList(range.start, range.end).clear()
            list.add(range.start, node)
            RowNode(list)
        }
        val nextSel = if (!range.isEmpty) {
            Selection.collapsed(range.path, range.start + 1)
        } else {
            Selection.collapsed(range.path.child(range.start, 1), 0)
        }
        return mutate(state, newRoot, nextSel)
    }

    private fun insertNthDerivative(state: EditorState): EditorState {
        val range = TreeOps.normalizeSelection(state.root, state.selection)
        val row = TreeOps.rowAt(state.root, range.path) ?: return state
        val body = if (!range.isEmpty) RowNode(row.children.subList(range.start, range.end).toList()) else RowNode()
        val node = MathNode.FuncCall(
            "nderivation_diff",
            listOf(RowNode(listOf(varToken("x"))), RowNode(listOf(digitToken('2'))), body),
        )
        val newRoot = TreeOps.replaceRow(state.root, range.path) { r ->
            val list = r.children.toMutableList()
            list.subList(range.start, range.end).clear()
            list.add(range.start, node)
            RowNode(list)
        }
        return mutate(state, newRoot, Selection.collapsed(range.path.child(range.start, 2), body.size))
    }

    private fun insertSigma(state: EditorState): EditorState {
        val range = TreeOps.normalizeSelection(state.root, state.selection)
        val row = TreeOps.rowAt(state.root, range.path) ?: return state
        val body = if (!range.isEmpty) RowNode(row.children.subList(range.start, range.end).toList()) else RowNode()
        val node = MathNode.FuncCall(
            "sigma_def",
            listOf(RowNode(listOf(varToken("k"))), RowNode(listOf(digitToken('1'))), RowNode(), body),
        )
        val newRoot = TreeOps.replaceRow(state.root, range.path) { r ->
            val list = r.children.toMutableList()
            list.subList(range.start, range.end).clear()
            list.add(range.start, node)
            RowNode(list)
        }
        return mutate(state, newRoot, Selection.collapsed(range.path.child(range.start, 2), 0))
    }

    private fun insertMatrix2x2(state: EditorState): EditorState {
        val range = TreeOps.normalizeSelection(state.root, state.selection)
        val row0 = MathNode.FuncCall("mat_row", listOf(RowNode(), RowNode()))
        val row1 = MathNode.FuncCall("mat_row", listOf(RowNode(), RowNode()))
        val mat = MathNode.FuncCall("mat", listOf(RowNode(listOf(row0)), RowNode(listOf(row1))))
        val newRoot = TreeOps.replaceRow(state.root, range.path) { r ->
            val list = r.children.toMutableList()
            list.subList(range.start, range.end).clear()
            list.add(range.start, mat)
            RowNode(list)
        }
        val firstCell = range.path.child(range.start, 0).child(0, 0)
        return mutate(state, newRoot, Selection.collapsed(firstCell, 0))
    }

    private fun insertSubscript(state: EditorState): EditorState {
        val range = TreeOps.normalizeSelection(state.root, state.selection)
        val row = TreeOps.rowAt(state.root, range.path) ?: return state
        val prev = if (range.start > 0) row.children[range.start - 1] as? MathNode.Token else null
        // Subscript `_` attaches only after an identifier letter so lone `{_}` is never produced.
        if (prev == null || prev.kind != TokenKind.VARIABLE || prev.text == "_") return state
        return insertToken(state, MathNode.Token(TokenKind.VARIABLE, "_"))
    }

    private fun insertSystem(state: EditorState, rowCount: Int): EditorState {
        val count = rowCount.coerceIn(2, 4)
        val range = TreeOps.normalizeSelection(state.root, state.selection)
        val row = TreeOps.rowAt(state.root, range.path) ?: return state

        val firstRow = if (!range.isEmpty) {
            RowNode(row.children.subList(range.start, range.end).toList())
        } else if (range.path.isRoot && !row.isEmpty) {
            // Convert entire root equation into row 0 of the system!
            row
        } else {
            RowNode()
        }
        val sysRows = List(count) { idx -> if (idx == 0) firstRow else RowNode() }
        val sys = MathNode.SystemNode(sysRows)

        if (range.isEmpty && range.path.isRoot && !row.isEmpty) {
            val newRoot = RowNode(listOf(sys))
            return mutate(state, newRoot, Selection.collapsed(SlotPath().child(0, 1), 0))
        }

        val newRoot = TreeOps.replaceRow(state.root, range.path) { r ->
            val list = r.children.toMutableList()
            list.subList(range.start, range.end).clear()
            list.add(range.start, sys)
            RowNode(list)
        }
        val targetSlot = if (firstRow.isEmpty) 0 else 1
        return mutate(state, newRoot, Selection.collapsed(range.path.child(range.start, targetSlot), 0))
    }

    private fun insertDerivative(state: EditorState): EditorState {
        val range = TreeOps.normalizeSelection(state.root, state.selection)
        val row = TreeOps.rowAt(state.root, range.path) ?: return state
        val body = if (!range.isEmpty) RowNode(row.children.subList(range.start, range.end).toList()) else RowNode()
        val node = MathNode.DerivNode(body = body, variable = RowNode(listOf(varToken("x"))))
        val newRoot = TreeOps.replaceRow(state.root, range.path) { r ->
            val list = r.children.toMutableList()
            list.subList(range.start, range.end).clear()
            list.add(range.start, node)
            RowNode(list)
        }
        // Slot 0 = variable (prefilled x), slot 1 = body (focus target).
        return mutate(state, newRoot, Selection.collapsed(range.path.child(range.start, 1), body.size))
    }

    private fun insertLimit(state: EditorState, direction: LimitDirection): EditorState {
        val range = TreeOps.normalizeSelection(state.root, state.selection)
        val row = TreeOps.rowAt(state.root, range.path) ?: return state
        val body = if (!range.isEmpty) RowNode(row.children.subList(range.start, range.end).toList()) else RowNode()
        val node = MathNode.LimitNode(
            variable = RowNode(listOf(varToken("x"))),
            target = RowNode(),
            body = body,
            direction = direction,
        )
        val newRoot = TreeOps.replaceRow(state.root, range.path) { r ->
            val list = r.children.toMutableList()
            list.subList(range.start, range.end).clear()
            list.add(range.start, node)
            RowNode(list)
        }
        return mutate(state, newRoot, Selection.collapsed(range.path.child(range.start, 1), 0))
    }

    private fun insertIntegral(state: EditorState, definite: Boolean): EditorState {
        val range = TreeOps.normalizeSelection(state.root, state.selection)
        val row = TreeOps.rowAt(state.root, range.path) ?: return state
        val body = if (!range.isEmpty) RowNode(row.children.subList(range.start, range.end).toList()) else RowNode()
        val node = if (definite) {
            MathNode.IntegralNode(body = body, lower = RowNode(), upper = RowNode())
        } else {
            MathNode.IntegralNode(body = body)
        }
        val newRoot = TreeOps.replaceRow(state.root, range.path) { r ->
            val list = r.children.toMutableList()
            list.subList(range.start, range.end).clear()
            list.add(range.start, node)
            RowNode(list)
        }
        return mutate(state, newRoot, Selection.collapsed(range.path.child(range.start, 0), 0))
    }

    private fun wrapSelectionOrCurrent(state: EditorState, kind: WrapKind): EditorState {
        val targetState = if (state.hasSelection) {
            state
        } else {
            // Auto-select current slot content if collapsed!
            val selected = SelectionOps.selectCurrentSlot(state.root, state.selection)
            state.copy(selection = selected)
        }
        return when (kind) {
            WrapKind.FRACTION -> insertFraction(targetState)
            WrapKind.SQRT -> insertOrWrapUnary(targetState, WrapKind.SQRT)
            WrapKind.CUBE_ROOT -> insertOrWrapUnary(targetState, WrapKind.CUBE_ROOT)
            WrapKind.NTH_ROOT -> insertOrWrapUnary(targetState, WrapKind.NTH_ROOT)
            WrapKind.POWER -> insertPower(targetState, presetExp = null, exitAfter = false)
            WrapKind.SQUARE -> insertPower(targetState, presetExp = RowNode(listOf(digitToken('2'))), exitAfter = true)
            WrapKind.CUBE -> insertPower(targetState, presetExp = RowNode(listOf(digitToken('3'))), exitAfter = true)
            WrapKind.RECIPROCAL -> insertPower(
                targetState,
                presetExp = RowNode(listOf(opToken("−"), digitToken('1'))),
                exitAfter = true,
            )

            WrapKind.PARENS -> insertOrWrapUnary(targetState, WrapKind.PARENS)
            WrapKind.ABS -> insertOrWrapUnary(targetState, WrapKind.ABS)
            WrapKind.NEGATE -> {
                val range = TreeOps.normalizeSelection(targetState.root, targetState.selection)
                val newRoot = TreeOps.replaceRow(targetState.root, range.path) { r ->
                    val list = r.children.toMutableList()
                    val slice = list.subList(range.start, range.end).toList()
                    list.subList(range.start, range.end).clear()
                    val wrapped = if (slice.size > 1) listOf(opToken("−"), MathNode.Parens(RowNode(slice))) else listOf(opToken("−")) + slice
                    list.addAll(range.start, wrapped)
                    RowNode(list)
                }
                mutate(state, newRoot, Selection.collapsed(range.path, range.start + 1))
            }

            WrapKind.LN -> insertFunction(targetState, "ln", 1)
            WrapKind.LOG10 -> insertFunction(targetState, "log10", 1)
            WrapKind.LOG_BASE -> insertFunction(targetState, "log", 2)
            WrapKind.SIN -> insertFunction(targetState, "sin", 1)
            WrapKind.COS -> insertFunction(targetState, "cos", 1)
            WrapKind.TAN -> insertFunction(targetState, "tan", 1)
        }
    }

    private data class SlurpTarget(
        val parentPath: SlotPath,
        val nodeIndex: Int,
        val slotIndex: Int,
        val wrapper: MathNode,
        val currentSlot: RowNode,
        val bounds: Pair<Int, Int>,
    )

    /**
     * Pulls the adjacent following term (or binary operator + term when the slot is non-empty)
     * from the parent row into the current wrapper's active slot.
     * Example: `52*(11|)+22` -> `52*(11+22|)`.
     */
    private fun slurpRight(state: EditorState): EditorState {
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
        return mutate(state, newRoot, Selection.collapsed(state.cursor.path, updatedSlot.size))
    }

    private fun canSlurpRightNow(state: EditorState): Boolean = resolveSlurpTarget(state) != null

    private fun resolveSlurpTarget(state: EditorState): SlurpTarget? {
        if (state.hasSelection) return null
        val cursor = state.cursor
        val parentPath = cursor.path.parent() ?: return null
        val step = cursor.path.lastStep() ?: return null
        val parentRow = TreeOps.rowAt(state.root, parentPath) ?: return null
        val wrapper = parentRow.children.getOrNull(step.nodeIndex) ?: return null
        if (wrapper is MathNode.SystemNode) return null
        if (step.slotIndex != wrapper.primarySlotIndex) return null
        val currentSlot = wrapper.slotAt(step.slotIndex)
        if (cursor.index != currentSlot.size) return null
        val allowBinaryOp = !currentSlot.isEmpty && wrapper.allowsBinaryOpSlurp()
        val bounds = SelectionOps.followingSlurpBounds(parentRow, step.nodeIndex + 1, allowBinaryOp) ?: return null
        return SlurpTarget(parentPath, step.nodeIndex, step.slotIndex, wrapper, currentSlot, bounds)
    }

    private fun MathNode.allowsBinaryOpSlurp(): Boolean =
        this is MathNode.Parens ||
            this is MathNode.Sqrt ||
            this is MathNode.Abs ||
            this is MathNode.NthRoot ||
            this is MathNode.FuncCall

    /**
     * Removes the enclosing wrapper construct while preserving its contents in the parent row.
     */
    private fun unwrapCurrent(state: EditorState): EditorState {
        val range = TreeOps.normalizeSelection(state.root, state.selection)
        val enclosing = findEnclosingNode(state.root, range.path) ?: return state
        val (node, parentPath, nodeIndex) = enclosing
        if (node is MathNode.SystemNode) return state

        val replacement: List<MathNode> = when (node) {
            is MathNode.Fraction -> when {
                node.den.isEmpty -> node.num.children
                node.num.isEmpty -> node.den.children
                else -> return state // Never flatten a complete fraction into `÷`.
            }

            is MathNode.Power -> node.base.children
            else -> node.slotAt(node.primarySlotIndex).children
        }

        return if (node is MathNode.Parens) {
            spliceReplacement(state, parentPath, nodeIndex, replacement, cursorOffset = replacement.size)
        } else {
            spliceGrouped(state, parentPath, nodeIndex, replacement, cursorAtEnd = true)
        }
    }

    private fun convertSqrtToNthRoot(state: EditorState, defaultDegree: String): EditorState {
        val found = findEnclosingOfType<MathNode.Sqrt>(state.root, state.cursor.path) ?: return state
        val (sqrtNode, parentPath, nodeIndex) = found
        val degTokens = defaultDegree.map { digitToken(it) }
        val nthRoot = MathNode.NthRoot(degree = RowNode(degTokens), radicand = sqrtNode.radicand)
        val newRoot = TreeOps.replaceRow(state.root, parentPath) { r ->
            val list = r.children.toMutableList()
            list[nodeIndex] = nthRoot
            RowNode(list)
        }
        // Focus degree slot so user can immediately type a different root index or keep `3`
        val degreePath = parentPath.child(nodeIndex, 0)
        val sel = if (degTokens.isNotEmpty()) {
            Selection.range(degreePath, 0, degTokens.size)
        } else {
            Selection.collapsed(degreePath, 0)
        }
        return mutate(state, newRoot, sel)
    }

    private fun convertNthRootToSqrt(state: EditorState): EditorState {
        val found = findEnclosingOfType<MathNode.NthRoot>(state.root, state.cursor.path) ?: return state
        val (nthNode, parentPath, nodeIndex) = found
        val sqrtNode = MathNode.Sqrt(radicand = nthNode.radicand)
        val newRoot = TreeOps.replaceRow(state.root, parentPath) { r ->
            val list = r.children.toMutableList()
            list[nodeIndex] = sqrtNode
            RowNode(list)
        }
        return mutate(state, newRoot, Selection.collapsed(parentPath.child(nodeIndex, 0), sqrtNode.radicand.size))
    }

    private fun swapFraction(state: EditorState): EditorState {
        val found = findEnclosingOfType<MathNode.Fraction>(state.root, state.cursor.path) ?: return state
        val (fracNode, parentPath, nodeIndex) = found
        val swapped = MathNode.Fraction(num = fracNode.den, den = fracNode.num)
        val newRoot = TreeOps.replaceRow(state.root, parentPath) { r ->
            val list = r.children.toMutableList()
            list[nodeIndex] = swapped
            RowNode(list)
        }
        return mutate(state, newRoot, Selection.collapsed(parentPath.child(nodeIndex, 0), swapped.num.size))
    }

    private fun addSystemRow(state: EditorState): EditorState {
        val found = findEnclosingOfType<MathNode.SystemNode>(state.root, state.cursor.path) ?: return state
        val (sysNode, parentPath, nodeIndex) = found
        if (sysNode.rows.size >= 4) return state
        val updated = sysNode.copy(rows = sysNode.rows + RowNode())
        val newRoot = TreeOps.replaceRow(state.root, parentPath) { r ->
            val list = r.children.toMutableList()
            list[nodeIndex] = updated
            RowNode(list)
        }
        return mutate(state, newRoot, Selection.collapsed(parentPath.child(nodeIndex, updated.rows.lastIndex), 0))
    }

    private fun removeSystemRow(state: EditorState): EditorState {
        val found = findEnclosingOfType<MathNode.SystemNode>(state.root, state.cursor.path) ?: return state
        val (sysNode, parentPath, nodeIndex) = found
        if (sysNode.rows.size <= 2) return state

        val targetSlot = state.cursor.path.steps
            .getOrNull(parentPath.depth)?.slotIndex
            ?.coerceIn(0, sysNode.rows.lastIndex)
            ?: sysNode.rows.lastIndex
        val updatedRows = sysNode.rows.toMutableList().also { it.removeAt(targetSlot) }
        val updated = sysNode.copy(rows = updatedRows)
        val newRoot = TreeOps.replaceRow(state.root, parentPath) { r ->
            val list = r.children.toMutableList()
            list[nodeIndex] = updated
            RowNode(list)
        }
        val focusSlot = (targetSlot - 1).coerceAtLeast(0)
        return mutate(state, newRoot, Selection.collapsed(parentPath.child(nodeIndex, focusSlot), updatedRows[focusSlot].size))
    }

    private fun backspace(state: EditorState): EditorState {
        val range = TreeOps.normalizeSelection(state.root, state.selection)
        if (!range.isEmpty) {
            val newRoot = TreeOps.replaceRow(state.root, range.path) { r ->
                val list = r.children.toMutableList()
                list.subList(range.start, range.end).clear()
                RowNode(list)
            }
            return mutate(state, newRoot, Selection.collapsed(range.path, range.start))
        }

        val cursor = TreeOps.clampCursor(state.root, state.selection.focus)
        val row = TreeOps.rowAt(state.root, cursor.path) ?: return state

        if (cursor.index > 0) {
            val prev = row.children[cursor.index - 1]
            if (prev.slotCount == 0 || prev.allSlotsEmpty()) {
                val newRoot = TreeOps.replaceRow(state.root, cursor.path) { r ->
                    val list = r.children.toMutableList()
                    list.removeAt(cursor.index - 1)
                    RowNode(list)
                }
                return mutate(state, newRoot, Selection.collapsed(cursor.path, cursor.index - 1))
            }
            // Non-destructive: step into the last slot of the structural node instead of deleting it!
            val lastSlotIdx = prev.slotCount - 1
            val lastSlot = prev.slotAt(lastSlotIdx)
            return state.copy(selection = Selection.collapsed(cursor.path.child(cursor.index - 1, lastSlotIdx), lastSlot.size))
        }

        // cursor.index == 0 inside a nested slot: unwrap safely without losing data
        val step = cursor.path.lastStep() ?: return state
        val parentPath = cursor.path.parent() ?: return state
        val parentRow = TreeOps.rowAt(state.root, parentPath) ?: return state
        val parentNode = parentRow.children.getOrNull(step.nodeIndex) ?: return state

        return when (parentNode) {
            is MathNode.Parens -> {
                val kept = parentNode.inner.children
                spliceReplacement(state, parentPath, step.nodeIndex, kept, cursorOffset = 0)
            }

            is MathNode.Sqrt, is MathNode.Abs -> {
                val kept = parentNode.slotAt(0).children
                spliceGrouped(state, parentPath, step.nodeIndex, kept, cursorAtEnd = false)
            }

            is MathNode.FuncCall -> {
                if (step.slotIndex == 0) {
                    val hasOtherNonEmpty = (1 until parentNode.args.size).any { !parentNode.args[it].isEmpty }
                    if (parentNode.args.size > 1 && (!parentNode.args[0].isEmpty || hasOtherNonEmpty)) {
                        // Exit cleanly before multi-arg calls without silently discarding other slots.
                        state.copy(selection = Selection.collapsed(parentPath, step.nodeIndex))
                    } else {
                        val kept = parentNode.slotAt(parentNode.primarySlotIndex).children
                        spliceGrouped(state, parentPath, step.nodeIndex, kept, cursorAtEnd = false)
                    }
                } else {
                    val prevSlot = parentNode.args[step.slotIndex - 1]
                    state.copy(selection = Selection.collapsed(parentPath.child(step.nodeIndex, step.slotIndex - 1), prevSlot.size))
                }
            }

            is MathNode.NthRoot -> when (step.slotIndex) {
                1 -> {
                    if (parentNode.degree.isEmpty) {
                        spliceGrouped(state, parentPath, step.nodeIndex, parentNode.radicand.children, cursorAtEnd = false)
                    } else {
                        // Move into degree so user can edit or delete the degree first!
                        state.copy(selection = Selection.collapsed(parentPath.child(step.nodeIndex, 0), parentNode.degree.size))
                    }
                }

                0 -> {
                    if (parentNode.degree.isEmpty) {
                        // Convert to Sqrt if radicand non-empty, or delete if empty
                        if (parentNode.radicand.isEmpty) {
                            spliceReplacement(state, parentPath, step.nodeIndex, emptyList(), cursorOffset = 0)
                        } else {
                            val newRoot = TreeOps.replaceRow(state.root, parentPath) { r ->
                                val list = r.children.toMutableList()
                                list[step.nodeIndex] = MathNode.Sqrt(parentNode.radicand)
                                RowNode(list)
                            }
                            mutate(state, newRoot, Selection.collapsed(parentPath.child(step.nodeIndex, 0), 0))
                        }
                    } else {
                        state.copy(selection = Selection.collapsed(parentPath, step.nodeIndex))
                    }
                }

                else -> state
            }

            is MathNode.Fraction -> when (step.slotIndex) {
                1 -> {
                    if (parentNode.den.isEmpty) {
                        spliceGrouped(state, parentPath, step.nodeIndex, parentNode.num.children, cursorAtEnd = true)
                    } else {
                        state.copy(selection = Selection.collapsed(parentPath.child(step.nodeIndex, 0), parentNode.num.size))
                    }
                }

                0 -> {
                    when {
                        parentNode.den.isEmpty ->
                            spliceGrouped(state, parentPath, step.nodeIndex, parentNode.num.children, cursorAtEnd = false)

                        parentNode.num.isEmpty ->
                            spliceGrouped(state, parentPath, step.nodeIndex, parentNode.den.children, cursorAtEnd = false)

                        else ->
                            // Non-destructive exit before fraction; never silently flatten into `÷`.
                            state.copy(selection = Selection.collapsed(parentPath, step.nodeIndex))
                    }
                }

                else -> state
            }

            is MathNode.Power -> when (step.slotIndex) {
                1 -> {
                    if (parentNode.exp.isEmpty) {
                        spliceGrouped(state, parentPath, step.nodeIndex, parentNode.base.children, cursorAtEnd = true)
                    } else {
                        state.copy(selection = Selection.collapsed(parentPath.child(step.nodeIndex, 0), parentNode.base.size))
                    }
                }

                0 -> {
                    if (parentNode.exp.isEmpty) {
                        spliceGrouped(state, parentPath, step.nodeIndex, parentNode.base.children, cursorAtEnd = false)
                    } else {
                        state.copy(selection = Selection.collapsed(parentPath, step.nodeIndex))
                    }
                }

                else -> state
            }

            is MathNode.SystemNode -> {
                if (row.isEmpty && parentNode.rows.size > 2) {
                    removeSystemRow(state)
                } else if (row.isEmpty && parentNode.rows.size == 2) {
                    val other = parentNode.rows[1 - step.slotIndex]
                    spliceReplacement(state, parentPath, step.nodeIndex, other.children, cursorOffset = other.size)
                } else if (step.slotIndex > 0) {
                    val prevRow = parentNode.rows[step.slotIndex - 1]
                    state.copy(selection = Selection.collapsed(parentPath.child(step.nodeIndex, step.slotIndex - 1), prevRow.size))
                } else {
                    state.copy(selection = Selection.collapsed(parentPath, step.nodeIndex))
                }
            }

            else -> {
                if (parentNode.allSlotsEmpty()) {
                    spliceReplacement(state, parentPath, step.nodeIndex, emptyList(), cursorOffset = 0)
                } else if (step.slotIndex > 0) {
                    val prevSlot = parentNode.slotAt(step.slotIndex - 1)
                    state.copy(selection = Selection.collapsed(parentPath.child(step.nodeIndex, step.slotIndex - 1), prevSlot.size))
                } else {
                    // At start of slot 0 on multi-slot calculus nodes: exit before node without losing other slots.
                    state.copy(selection = Selection.collapsed(parentPath, step.nodeIndex))
                }
            }
        }
    }

    private fun deleteForward(state: EditorState): EditorState {
        if (state.hasSelection) return backspace(state)
        if (canSlurpRightNow(state)) return slurpRight(state)

        val cursor = state.cursor
        val row = TreeOps.rowAt(state.root, cursor.path) ?: return state
        if (cursor.index < row.size) {
            val next = row.children[cursor.index]
            if (next.slotCount == 0 || next.allSlotsEmpty()) {
                val newRoot = TreeOps.replaceRow(state.root, cursor.path) { r ->
                    val list = r.children.toMutableList()
                    list.removeAt(cursor.index)
                    RowNode(list)
                }
                return mutate(state, newRoot, Selection.collapsed(cursor.path, cursor.index))
            }
            return state.copy(selection = Selection.collapsed(cursor.path.child(cursor.index, 0), 0))
        }
        return state
    }

    private fun cutSelection(state: EditorState): EditorState {
        val range = TreeOps.normalizeSelection(state.root, state.selection)
        if (range.isEmpty) return state
        val row = TreeOps.rowAt(state.root, range.path) ?: return state
        val copied = row.children.subList(range.start, range.end).toList()
        val newRoot = TreeOps.replaceRow(state.root, range.path) { r ->
            val list = r.children.toMutableList()
            list.subList(range.start, range.end).clear()
            RowNode(list)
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
            RowNode(list)
        }
        return mutate(state, newRoot, Selection.collapsed(range.path, range.start + nodes.size))
    }

    private fun spliceReplacement(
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
            RowNode(list)
        }
        return mutate(state, newRoot, Selection.collapsed(parentPath, nodeIndex + cursorOffset))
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
        return state.copy(selection = Selection.collapsed(next))
    }

    private fun extendSelection(state: EditorState, step: (Cursor) -> Cursor): EditorState {
        val nextFocus = step(state.cursor)
        return state.copy(selection = Selection(anchor = state.selection.anchor, focus = nextFocus))
    }

    private fun undo(state: EditorState): EditorState {
        val prev = state.undoStack.lastOrNull() ?: return state
        val remainingUndo = state.undoStack.dropLast(1)
        val nextRedo = (state.redoStack + state.snapshot()).takeLast(EditorState.MAX_UNDO_DEPTH)
        return state.copy(
            root = prev.root,
            selection = Selection(
                anchor = TreeOps.clampCursor(prev.root, prev.selection.anchor),
                focus = TreeOps.clampCursor(prev.root, prev.selection.focus),
            ),
            undoStack = remainingUndo,
            redoStack = nextRedo,
        )
    }

    private fun redo(state: EditorState): EditorState {
        val next = state.redoStack.lastOrNull() ?: return state
        val remainingRedo = state.redoStack.dropLast(1)
        val nextUndo = (state.undoStack + state.snapshot()).takeLast(EditorState.MAX_UNDO_DEPTH)
        return state.copy(
            root = next.root,
            selection = Selection(
                anchor = TreeOps.clampCursor(next.root, next.selection.anchor),
                focus = TreeOps.clampCursor(next.root, next.selection.focus),
            ),
            undoStack = nextUndo,
            redoStack = remainingRedo,
        )
    }

    private fun spliceGrouped(
        state: EditorState,
        parentPath: SlotPath,
        nodeIndex: Int,
        replacement: List<MathNode>,
        cursorAtEnd: Boolean,
    ): EditorState {
        val parentRow = TreeOps.rowAt(state.root, parentPath) ?: return state
        val hasTopLevelOp = replacement.any { it is MathNode.Token && (it.kind == TokenKind.OPERATOR || it.kind == TokenKind.RELATION) }
        val finalNodes = if (parentRow.size > 1 && hasTopLevelOp) {
            listOf(MathNode.Parens(RowNode(replacement)))
        } else {
            replacement
        }
        val offset = if (cursorAtEnd) finalNodes.size else 0
        return spliceReplacement(state, parentPath, nodeIndex, finalNodes, cursorOffset = offset)
    }

    private fun unwrapIfSingleParens(nodes: List<MathNode>): List<MathNode> =
        if (nodes.size == 1 && nodes[0] is MathNode.Parens) {
            (nodes[0] as MathNode.Parens).inner.children
        } else {
            nodes.toList()
        }

    private fun findEnclosingNode(root: RowNode, path: SlotPath): Triple<MathNode, SlotPath, Int>? {
        val step = path.lastStep() ?: return null
        val parentPath = path.parent() ?: return null
        val parentRow = TreeOps.rowAt(root, parentPath) ?: return null
        val node = parentRow.children.getOrNull(step.nodeIndex) ?: return null
        return Triple(node, parentPath, step.nodeIndex)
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
