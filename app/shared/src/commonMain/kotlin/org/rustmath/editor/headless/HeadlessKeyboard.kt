package org.rustmath.editor.headless

import org.rustmath.editor.engine.EditorCommand
import org.rustmath.editor.engine.MathEditorEngine
import org.rustmath.editor.engine.WrapKind
import org.rustmath.editor.io.ProtocolSerializer
import org.rustmath.editor.model.BinomKind
import org.rustmath.editor.model.ContextCapabilities
import org.rustmath.editor.model.EditorState
import org.rustmath.editor.model.InputValidation
import org.rustmath.editor.model.MathNode
import org.rustmath.editor.model.NormalizedRange
import org.rustmath.editor.model.RowNode
import org.rustmath.editor.model.SlotPath
import org.rustmath.editor.model.TreeOps

sealed interface KeyAction {
    data class Tap(val keyId: KeyId) : KeyAction
    data class FlickUp(val keyId: KeyId) : KeyAction
    data class LongPress(val keyId: KeyId, val variantIndex: Int = 0) : KeyAction
    data class SwitchTab(val tab: KeyboardTab) : KeyAction
    data class Command(val command: EditorCommand) : KeyAction
    data class TapTree(val path: SlotPath, val index: Int) : KeyAction
}

/**
 * Pure, UI-independent headless keyboard and editor session for deterministic scenario testing
 * and shared controller logic across Android and Desktop.
 */
class HeadlessEditorSession(
    initialState: EditorState = EditorState.EMPTY,
) {
    var state: EditorState = initialState
        private set

    var activeTab: KeyboardTab = KeyboardTab.MAIN
        private set

    fun dispatch(action: KeyAction): EditorState {
        when (action) {
            is KeyAction.SwitchTab -> {
                activeTab = action.tab
                return state
            }

            is KeyAction.Tap -> {
                state = MathEditorEngine.reduce(state, MathKeyboardLayouts.commandFor(action.keyId))
            }

            is KeyAction.FlickUp -> {
                val spec = findSpec(action.keyId)
                val cmd = spec?.flickUp?.command() ?: MathKeyboardLayouts.commandFor(action.keyId)
                state = MathEditorEngine.reduce(state, cmd)
            }

            is KeyAction.LongPress -> {
                val spec = findSpec(action.keyId)
                val cmd = spec?.variants?.getOrNull(action.variantIndex)?.command()
                    ?: MathKeyboardLayouts.commandFor(action.keyId)
                state = MathEditorEngine.reduce(state, cmd)
            }

            is KeyAction.Command -> {
                state = MathEditorEngine.reduce(state, action.command)
            }

            is KeyAction.TapTree -> {
                state = MathEditorEngine.reduce(state, EditorCommand.TapSlot(action.path, action.index))
            }
        }
        return state
    }

    fun dispatch(command: EditorCommand): EditorState = dispatch(KeyAction.Command(command))

    fun tap(keyId: KeyId): EditorState = dispatch(KeyAction.Tap(keyId))

    fun flickUp(keyId: KeyId): EditorState = dispatch(KeyAction.FlickUp(keyId))

    fun longPress(keyId: KeyId, variantIndex: Int = 0): EditorState =
        dispatch(KeyAction.LongPress(keyId, variantIndex))

    fun capabilities(): ContextCapabilities = MathEditorEngine.capabilities(state)

    fun validation(): InputValidation = MathEditorEngine.validate(state)

    fun toProtocol(): String = ProtocolSerializer.serialize(state.root)

    /**
     * Executes a compact, whitespace-separated user scenario script for deterministic headless testing.
     *
     * Supports: numbers (`0..9`, `3.14`), single-letter variables, constants (`pi`, `e`, `inf`, `i`),
     * operators/relations (`+`, `-`, `*`, `div`, `=`, `<`, `<=`, `>`, `>=`, `!=`, `,`), templates
     * (`/`, `sqrt`, `cbrt`, `nroot`, `^`, `sq`, `cube`, `inv`, `(`, `)`, `abs`, `ln`, `log10`, `log`,
     * `log2`, `exp_e`, `sys2`, `sys3`, `sin`..`tanh`, `deriv`, `nderiv`, `prime`, `dprime`, `lim`,
     * `lim_l`, `lim_r`, `int`, `intdef`, `sigma`, `mat`, `det`, `!`, `deg`, `choose`, `perm`, `re`,
     * `im`, `conj`, `_`), navigation (`<-`, `->`, `up`, `down`, `home`, `end`, `next`), selection,
     * `flick:<key>`, `lp:<key>:<variantIdx>`, and `paste_text:<raw>`.
     */
    fun runScript(script: String): EditorState {
        val tokens = script.trim().split(Regex("\\s+")).filter { it.isNotEmpty() }
        for (tok in tokens) {
            executeScriptToken(tok)
        }
        return state
    }

    private fun executeScriptToken(tok: String) {
        if (tok.startsWith("lp:")) {
            val parts = tok.split(':')
            val key = parseKeyToken(parts[1])
            val idx = parts.getOrNull(2)?.toIntOrNull() ?: 0
            longPress(key, idx)
            return
        }
        if (tok.startsWith("flick:")) {
            flickUp(parseKeyToken(tok.removePrefix("flick:")))
            return
        }
        if (tok.startsWith("paste_text:")) {
            dispatch(EditorCommand.PasteText(tok.removePrefix("paste_text:")))
            return
        }
        if (tok.startsWith("hw:")) {
            for (ch in tok.removePrefix("hw:")) {
                dispatch(EditorCommand.HardwareTypeChar(ch))
            }
            return
        }
        val mapped = SCRIPT_KEY_MAP[tok]
        if (mapped != null) {
            tap(mapped)
            return
        }
        val cmd = SCRIPT_COMMAND_MAP[tok]
        if (cmd != null) {
            dispatch(cmd)
            return
        }
        if (tok.all { it.isDigit() || it == '.' }) {
            for (ch in tok) {
                if (ch == '.') dispatch(EditorCommand.InsertDecimal) else dispatch(EditorCommand.InsertDigit(ch))
            }
        } else if (tok.length == 1 && tok[0].isLetter()) {
            dispatch(EditorCommand.InsertVariable(tok))
        } else {
            error("Unknown headless script token: '$tok'")
        }
    }

    private fun findSpec(keyId: KeyId): KeySpec? {
        val activeHit = MathKeyboardLayouts.rowsFor(activeTab).flatMap { it.keys }.firstOrNull { it.keyId == keyId }
        return activeHit ?: MathKeyboardLayouts.allSpecs().firstOrNull { it.keyId == keyId }
    }

    private fun parseKeyToken(name: String): KeyId = when (name.lowercase()) {
        "sqrt" -> KeyId.SQRT
        "sq" -> KeyId.SQUARE
        "frac", "/" -> KeyId.FRACTION
        "mfrac" -> KeyId.MIXED_FRACTION
        "x" -> KeyId.VAR_X
        "pi" -> KeyId.CONST_PI
        "pow", "^" -> KeyId.POWER
        "=" -> KeyId.EQ
        "bs" -> KeyId.BACKSPACE
        "exp_e", "expe" -> KeyId.EXP_E
        else -> KeyId.valueOf(name.uppercase())
    }

    /**
     * Renders a deterministic snapshot of the AST with `|` for cursor and `[...]` for selection.
     */
    fun toDebugTree(): String {
        val range = TreeOps.normalizeSelection(state.root, state.selection)
        return renderRowDebug(state.root, SlotPath(), range)
    }

    private fun renderRowDebug(row: RowNode, path: SlotPath, sel: NormalizedRange): String {
        val sb = StringBuilder()
        val isSelRow = sel.path == path
        for (i in 0..row.size) {
            if (isSelRow && sel.isEmpty && sel.start == i) sb.append('|')
            if (isSelRow && !sel.isEmpty && sel.start == i) sb.append('[')
            if (isSelRow && !sel.isEmpty && sel.end == i) sb.append(']')
            if (i < row.size) sb.append(renderNodeDebug(row.children[i], path, i, sel))
        }
        return sb.toString()
    }

    private fun renderNodeDebug(node: MathNode, parentPath: SlotPath, idx: Int, sel: NormalizedRange): String = when (node) {
        is MathNode.Token -> node.text
        is MathNode.Fraction -> "Frac(${renderRowDebug(node.num, parentPath.child(idx, 0), sel)}, ${renderRowDebug(node.den, parentPath.child(idx, 1), sel)})"
        is MathNode.MixedFraction -> "MFrac(${renderRowDebug(node.whole, parentPath.child(idx, 0), sel)}, ${renderRowDebug(node.num, parentPath.child(idx, 1), sel)}, ${renderRowDebug(node.den, parentPath.child(idx, 2), sel)})"
        is MathNode.Sup -> "Sup(${renderRowDebug(node.exp, parentPath.child(idx, 0), sel)})"
        is MathNode.Sub -> "Sub(${renderRowDebug(node.sub, parentPath.child(idx, 0), sel)})"
        is MathNode.Root -> if (node.degree == null) {
            "Sqrt(${renderRowDebug(node.radicand, parentPath.child(idx, 1), sel)})"
        } else {
            "Root(${renderRowDebug(node.degree, parentPath.child(idx, 0), sel)}, ${renderRowDebug(node.radicand, parentPath.child(idx, 1), sel)})"
        }

        is MathNode.Abs -> "Abs(${renderRowDebug(node.inner, parentPath.child(idx, 0), sel)})"
        is MathNode.Binom -> {
            val tag = if (node.kind == BinomKind.CHOOSE) "Choose" else "Perm"
            "$tag(${renderRowDebug(node.n, parentPath.child(idx, 0), sel)}, ${renderRowDebug(node.k, parentPath.child(idx, 1), sel)})"
        }

        is MathNode.MatrixNode -> {
            val rows = node.rows.mapIndexed { r, rowCells ->
                val cells = rowCells.mapIndexed { c, cell ->
                    renderRowDebug(cell, parentPath.child(idx, node.slotIndexOf(r, c)), sel)
                }.joinToString(", ")
                "[$cells]"
            }.joinToString("; ")
            "Mat($rows)"
        }

        is MathNode.FuncHead -> node.name
        is MathNode.DerivHead -> if (node.order == null) {
            "d/d${renderRowDebug(node.variable, parentPath.child(idx, 1), sel)}"
        } else {
            "d^${renderRowDebug(node.order, parentPath.child(idx, 0), sel)}/d${renderRowDebug(node.variable, parentPath.child(idx, 1), sel)}"
        }

        is MathNode.LimitHead -> "Lim(${renderRowDebug(node.variable, parentPath.child(idx, 0), sel)}->${renderRowDebug(node.target, parentPath.child(idx, 1), sel)})"
        is MathNode.SigmaHead -> "Sig(${renderRowDebug(node.variable, parentPath.child(idx, 0), sel)}=${renderRowDebug(node.lower, parentPath.child(idx, 1), sel)}..${renderRowDebug(node.upper, parentPath.child(idx, 2), sel)})"

        is MathNode.SystemNode -> {
            val rows = node.rows.mapIndexed { s, r -> renderRowDebug(r, parentPath.child(idx, s), sel) }.joinToString("; ")
            "Sys($rows)"
        }

        is MathNode.IntegralNode -> if (node.isDefinite) {
            "IntDef(${renderRowDebug(node.lower!!, parentPath.child(idx, 0), sel)}, ${renderRowDebug(node.upper!!, parentPath.child(idx, 1), sel)}, ${renderRowDebug(node.body, parentPath.child(idx, 2), sel)})"
        } else {
            "Int(${renderRowDebug(node.body, parentPath.child(idx, 2), sel)})"
        }
    }

    companion object {
        private val SCRIPT_KEY_MAP = mapOf(
            "+" to KeyId.ADD, "-" to KeyId.SUB, "−" to KeyId.SUB,
            "*" to KeyId.MUL, "×" to KeyId.MUL, "·" to KeyId.MUL,
            "div" to KeyId.DIV_OP, "÷" to KeyId.DIV_OP,
            "/" to KeyId.FRACTION, "frac" to KeyId.FRACTION, "mfrac" to KeyId.MIXED_FRACTION,
            "=" to KeyId.EQ, "<" to KeyId.LT, "<=" to KeyId.LE, "≤" to KeyId.LE,
            ">" to KeyId.GT, ">=" to KeyId.GE, "≥" to KeyId.GE, "!=" to KeyId.NEQ, "≠" to KeyId.NEQ,
            "," to KeyId.COMMA, "." to KeyId.DECIMAL, "(" to KeyId.LPAREN, ")" to KeyId.RPAREN,
            "sqrt" to KeyId.SQRT, "cbrt" to KeyId.CUBE_ROOT, "nroot" to KeyId.NTH_ROOT,
            "^" to KeyId.POWER, "pow" to KeyId.POWER, "sq" to KeyId.SQUARE, "cube" to KeyId.CUBE, "inv" to KeyId.RECIPROCAL,
            "abs" to KeyId.ABS, "ln" to KeyId.LN, "log10" to KeyId.LOG10, "log" to KeyId.LOG_BASE,
            "log2" to KeyId.LOG2, "exp_e" to KeyId.EXP_E,
            "sys2" to KeyId.SYSTEM_2, "sys3" to KeyId.SYSTEM_3,
            "sin" to KeyId.SIN, "cos" to KeyId.COS, "tan" to KeyId.TAN, "cot" to KeyId.COT,
            "sec" to KeyId.SEC, "csc" to KeyId.CSC,
            "asin" to KeyId.ASIN, "acos" to KeyId.ACOS, "atan" to KeyId.ATAN, "acot" to KeyId.ACOT,
            "sinh" to KeyId.SINH, "cosh" to KeyId.COSH, "tanh" to KeyId.TANH,
            "!" to KeyId.FACTORIAL, "deg" to KeyId.DEGREE,
            "choose" to KeyId.CHOOSE, "perm" to KeyId.PERMUTATION,
            "re" to KeyId.REAL_PART, "im" to KeyId.IMAG_PART, "conj" to KeyId.CONJUGATE,
            "deriv" to KeyId.DERIV, "nderiv" to KeyId.NTH_DERIV,
            "prime" to KeyId.PRIME, "dprime" to KeyId.DOUBLE_PRIME,
            "lim" to KeyId.LIMIT, "lim_l" to KeyId.LIMIT_LEFT, "lim_r" to KeyId.LIMIT_RIGHT,
            "int" to KeyId.INTEGRAL, "intdef" to KeyId.INTEGRAL_DEF,
            "sigma" to KeyId.SIGMA, "mat" to KeyId.MATRIX_2X2, "det" to KeyId.DET, "_" to KeyId.SUBSCRIPT,
            "pi" to KeyId.CONST_PI, "e" to KeyId.CONST_E, "inf" to KeyId.CONST_INF, "i" to KeyId.CONST_I,
        )

        private val SCRIPT_COMMAND_MAP = mapOf(
            "left" to EditorCommand.MoveLeft, "<-" to EditorCommand.MoveLeft,
            "right" to EditorCommand.MoveRight, "->" to EditorCommand.MoveRight,
            "up" to EditorCommand.MoveUp, "down" to EditorCommand.MoveDown,
            "home" to EditorCommand.MoveToStart, "end" to EditorCommand.MoveToEnd,
            "next" to EditorCommand.JumpNextSlot,
            "sel_left" to EditorCommand.SelectLeft, "sel_right" to EditorCommand.SelectRight,
            "expand" to EditorCommand.ExpandSelection, "shrink" to EditorCommand.ShrinkSelection,
            "select_slot" to EditorCommand.SelectSlot, "select_all" to EditorCommand.SelectAll,
            "clear_sel" to EditorCommand.ClearSelection,
            "space" to EditorCommand.SpaceKey,
            "lin_pow" to EditorCommand.InsertPowerLinear,
            "lin_frac" to EditorCommand.InsertFractionLinear,
            "lin_sub" to EditorCommand.InsertSubscriptLinear,
            "slurp" to EditorCommand.SlurpRight, "unwrap" to EditorCommand.UnwrapCurrent,
            "to_cbrt" to EditorCommand.ConvertSqrtToNthRoot("3"), "to_sqrt" to EditorCommand.ConvertNthRootToSqrt,
            "toggle_root" to EditorCommand.ToggleRootDegree, "toggle_int" to EditorCommand.ToggleIntegralBounds,
            "swap_frac" to EditorCommand.SwapFraction,
            "add_row" to EditorCommand.AddSystemRow(), "rm_row" to EditorCommand.RemoveSystemRow,
            "add_mat_row" to EditorCommand.AddMatrixRow(), "add_mat_col" to EditorCommand.AddMatrixCol(),
            "rm_mat_row" to EditorCommand.RemoveMatrixRow, "rm_mat_col" to EditorCommand.RemoveMatrixCol,
            "cut" to EditorCommand.Cut, "copy" to EditorCommand.Copy, "paste" to EditorCommand.Paste,
            "wrap_frac" to EditorCommand.WrapWith(WrapKind.FRACTION),
            "wrap_sqrt" to EditorCommand.WrapWith(WrapKind.SQRT),
            "wrap_cbrt" to EditorCommand.WrapWith(WrapKind.CUBE_ROOT),
            "wrap_nroot" to EditorCommand.WrapWith(WrapKind.NTH_ROOT),
            "wrap_pow" to EditorCommand.WrapWith(WrapKind.POWER),
            "wrap_sq" to EditorCommand.WrapWith(WrapKind.SQUARE),
            "wrap_parens" to EditorCommand.WrapWith(WrapKind.PARENS),
            "wrap_abs" to EditorCommand.WrapWith(WrapKind.ABS),
            "bs" to EditorCommand.Backspace, "del" to EditorCommand.DeleteForward,
            "clear" to EditorCommand.ClearAll, "undo" to EditorCommand.Undo, "redo" to EditorCommand.Redo,
        )
    }
}
