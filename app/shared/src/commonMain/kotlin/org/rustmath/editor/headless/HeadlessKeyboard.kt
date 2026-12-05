package org.rustmath.editor.headless

import org.rustmath.editor.engine.EditorCommand
import org.rustmath.editor.engine.MathEditorEngine
import org.rustmath.editor.engine.WrapKind
import org.rustmath.editor.io.ProtocolSerializer
import org.rustmath.editor.model.ContextCapabilities
import org.rustmath.editor.model.EditorState
import org.rustmath.editor.model.InputValidation
import org.rustmath.editor.model.LimitDirection
import org.rustmath.editor.model.MathNode
import org.rustmath.editor.model.RowNode
import org.rustmath.editor.model.SlotPath
import org.rustmath.editor.model.TreeOps

enum class KeyboardTab {
    MAIN,
    ALGEBRA,
    ABC,
    CALCULUS,
}

enum class KeyId {
    // Digits & punctuation
    DIGIT_0, DIGIT_1, DIGIT_2, DIGIT_3, DIGIT_4,
    DIGIT_5, DIGIT_6, DIGIT_7, DIGIT_8, DIGIT_9,
    DECIMAL, COMMA,

    // Common variables & constants
    VAR_X, VAR_Y, VAR_Z, VAR_A, VAR_B, VAR_C, VAR_N, VAR_T,
    CONST_PI, CONST_E, CONST_I, CONST_INF,

    // Operators & relations
    ADD, SUB, MUL, DIV_OP,
    EQ, NEQ, LT, LE, GT, GE,

    // Structural templates
    LPAREN, RPAREN, FRACTION, SQRT, CUBE_ROOT, NTH_ROOT,
    SQUARE, POWER, CUBE, RECIPROCAL, ABS,
    LN, LOG10, LOG_BASE,
    SYSTEM_2, SYSTEM_3,
    SIN, COS, TAN, COT,
    DERIV, LIMIT, INTEGRAL, INTEGRAL_DEF,

    // Navigation & editing
    LEFT, RIGHT, UP, DOWN, NEXT_SLOT,
    BACKSPACE, DELETE_FORWARD, CLEAR_ALL,
    UNDO, REDO,
    EXPAND_SELECTION, SHRINK_SELECTION, SELECT_SLOT,
    SLURP_RIGHT, UNWRAP, SWAP_FRACTION, CONVERT_TO_CBRT,
    CUT, COPY, PASTE,
}

data class KeyVariant(
    val label: String,
    val keyId: KeyId,
)

data class KeySpec(
    val keyId: KeyId,
    val label: String,
    val variants: List<KeyVariant> = emptyList(),
    val isPrimaryAccent: Boolean = false,
    val isTonal: Boolean = false,
    val customCommand: EditorCommand? = null,
) {
    fun primaryCommand(): EditorCommand = customCommand ?: MathKeyboardLayouts.commandFor(keyId)
}

object MathKeyboardLayouts {
    fun commandFor(keyId: KeyId): EditorCommand = when (keyId) {
        KeyId.DIGIT_0 -> EditorCommand.InsertDigit('0')
        KeyId.DIGIT_1 -> EditorCommand.InsertDigit('1')
        KeyId.DIGIT_2 -> EditorCommand.InsertDigit('2')
        KeyId.DIGIT_3 -> EditorCommand.InsertDigit('3')
        KeyId.DIGIT_4 -> EditorCommand.InsertDigit('4')
        KeyId.DIGIT_5 -> EditorCommand.InsertDigit('5')
        KeyId.DIGIT_6 -> EditorCommand.InsertDigit('6')
        KeyId.DIGIT_7 -> EditorCommand.InsertDigit('7')
        KeyId.DIGIT_8 -> EditorCommand.InsertDigit('8')
        KeyId.DIGIT_9 -> EditorCommand.InsertDigit('9')
        KeyId.DECIMAL -> EditorCommand.InsertDecimal
        KeyId.COMMA -> EditorCommand.InsertComma

        KeyId.VAR_X -> EditorCommand.InsertVariable("x")
        KeyId.VAR_Y -> EditorCommand.InsertVariable("y")
        KeyId.VAR_Z -> EditorCommand.InsertVariable("z")
        KeyId.VAR_A -> EditorCommand.InsertVariable("a")
        KeyId.VAR_B -> EditorCommand.InsertVariable("b")
        KeyId.VAR_C -> EditorCommand.InsertVariable("c")
        KeyId.VAR_N -> EditorCommand.InsertVariable("n")
        KeyId.VAR_T -> EditorCommand.InsertVariable("t")
        KeyId.CONST_PI -> EditorCommand.InsertConstant("π")
        KeyId.CONST_E -> EditorCommand.InsertConstant("e")
        KeyId.CONST_I -> EditorCommand.InsertConstant("i")
        KeyId.CONST_INF -> EditorCommand.InsertConstant("∞")

        KeyId.ADD -> EditorCommand.InsertOperator("+")
        KeyId.SUB -> EditorCommand.InsertOperator("−")
        KeyId.MUL -> EditorCommand.InsertOperator("·")
        KeyId.DIV_OP -> EditorCommand.InsertOperator("÷")
        KeyId.EQ -> EditorCommand.InsertRelation("=")
        KeyId.NEQ -> EditorCommand.InsertRelation("≠")
        KeyId.LT -> EditorCommand.InsertRelation("<")
        KeyId.LE -> EditorCommand.InsertRelation("≤")
        KeyId.GT -> EditorCommand.InsertRelation(">")
        KeyId.GE -> EditorCommand.InsertRelation("≥")

        KeyId.LPAREN -> EditorCommand.InsertParens
        KeyId.RPAREN -> EditorCommand.InsertRightParen
        KeyId.FRACTION -> EditorCommand.InsertFraction
        KeyId.SQRT -> EditorCommand.InsertSqrt
        KeyId.CUBE_ROOT -> EditorCommand.InsertCubeRoot
        KeyId.NTH_ROOT -> EditorCommand.InsertNthRoot
        KeyId.SQUARE -> EditorCommand.InsertSquare
        KeyId.POWER -> EditorCommand.InsertPower
        KeyId.CUBE -> EditorCommand.InsertCube
        KeyId.RECIPROCAL -> EditorCommand.InsertReciprocal
        KeyId.ABS -> EditorCommand.InsertAbs
        KeyId.LN -> EditorCommand.InsertFunction("ln", 1)
        KeyId.LOG10 -> EditorCommand.InsertFunction("log10", 1)
        KeyId.LOG_BASE -> EditorCommand.InsertFunction("log", 2)
        KeyId.SYSTEM_2 -> EditorCommand.InsertSystem(2)
        KeyId.SYSTEM_3 -> EditorCommand.InsertSystem(3)
        KeyId.SIN -> EditorCommand.InsertFunction("sin", 1)
        KeyId.COS -> EditorCommand.InsertFunction("cos", 1)
        KeyId.TAN -> EditorCommand.InsertFunction("tan", 1)
        KeyId.COT -> EditorCommand.InsertFunction("cot", 1)
        KeyId.DERIV -> EditorCommand.InsertDerivative
        KeyId.LIMIT -> EditorCommand.InsertLimit(LimitDirection.BOTH)
        KeyId.INTEGRAL -> EditorCommand.InsertIntegral(definite = false)
        KeyId.INTEGRAL_DEF -> EditorCommand.InsertIntegral(definite = true)

        KeyId.LEFT -> EditorCommand.MoveLeft
        KeyId.RIGHT -> EditorCommand.MoveRight
        KeyId.UP -> EditorCommand.MoveUp
        KeyId.DOWN -> EditorCommand.MoveDown
        KeyId.NEXT_SLOT -> EditorCommand.JumpNextSlot
        KeyId.BACKSPACE -> EditorCommand.Backspace
        KeyId.DELETE_FORWARD -> EditorCommand.DeleteForward
        KeyId.CLEAR_ALL -> EditorCommand.ClearAll
        KeyId.UNDO -> EditorCommand.Undo
        KeyId.REDO -> EditorCommand.Redo
        KeyId.EXPAND_SELECTION -> EditorCommand.ExpandSelection
        KeyId.SHRINK_SELECTION -> EditorCommand.ShrinkSelection
        KeyId.SELECT_SLOT -> EditorCommand.SelectSlot
        KeyId.SLURP_RIGHT -> EditorCommand.SlurpRight
        KeyId.UNWRAP -> EditorCommand.UnwrapCurrent
        KeyId.SWAP_FRACTION -> EditorCommand.SwapFraction
        KeyId.CONVERT_TO_CBRT -> EditorCommand.ConvertSqrtToNthRoot("3")
        KeyId.CUT -> EditorCommand.Cut
        KeyId.COPY -> EditorCommand.Copy
        KeyId.PASTE -> EditorCommand.Paste
    }

    val mainGrid: List<List<KeySpec>> = listOf(
        listOf(
            KeySpec(KeyId.LPAREN, "(", isTonal = true),
            KeySpec(KeyId.RPAREN, ")", isTonal = true),
            KeySpec(
                KeyId.SQRT,
                "√□",
                variants = listOf(
                    KeyVariant("∛□", KeyId.CUBE_ROOT),
                    KeyVariant("ⁿ√□", KeyId.NTH_ROOT),
                ),
                isTonal = true,
            ),
            KeySpec(
                KeyId.SQUARE,
                "□²",
                variants = listOf(
                    KeyVariant("□ⁿ", KeyId.POWER),
                    KeyVariant("□³", KeyId.CUBE),
                    KeyVariant("□⁻¹", KeyId.RECIPROCAL),
                ),
                isTonal = true,
            ),
            KeySpec(
                KeyId.FRACTION,
                "a/b",
                variants = listOf(
                    KeyVariant("|□|", KeyId.ABS),
                    KeyVariant("{2×2", KeyId.SYSTEM_2),
                    KeyVariant("{3×3", KeyId.SYSTEM_3),
                ),
                isTonal = true,
            ),
        ),
        listOf(
            KeySpec(
                KeyId.VAR_X,
                "x",
                variants = listOf(
                    KeyVariant("y", KeyId.VAR_Y),
                    KeyVariant("z", KeyId.VAR_Z),
                    KeyVariant("a", KeyId.VAR_A),
                    KeyVariant("b", KeyId.VAR_B),
                    KeyVariant("c", KeyId.VAR_C),
                ),
                isTonal = true,
            ),
            KeySpec(KeyId.DIGIT_7, "7"),
            KeySpec(KeyId.DIGIT_8, "8"),
            KeySpec(KeyId.DIGIT_9, "9"),
            KeySpec(KeyId.DIV_OP, "÷", variants = listOf(KeyVariant("a/b", KeyId.FRACTION)), isTonal = true),
        ),
        listOf(
            KeySpec(
                KeyId.CONST_PI,
                "π",
                variants = listOf(
                    KeyVariant("e", KeyId.CONST_E),
                    KeyVariant("∞", KeyId.CONST_INF),
                    KeyVariant("i", KeyId.CONST_I),
                ),
                isTonal = true,
            ),
            KeySpec(KeyId.DIGIT_4, "4"),
            KeySpec(KeyId.DIGIT_5, "5"),
            KeySpec(KeyId.DIGIT_6, "6"),
            KeySpec(KeyId.MUL, "×", isTonal = true),
        ),
        listOf(
            KeySpec(
                KeyId.POWER,
                "□ⁿ",
                variants = listOf(
                    KeyVariant("ln", KeyId.LN),
                    KeyVariant("log₁₀", KeyId.LOG10),
                    KeyVariant("logₐ", KeyId.LOG_BASE),
                ),
                isTonal = true,
            ),
            KeySpec(KeyId.DIGIT_1, "1"),
            KeySpec(KeyId.DIGIT_2, "2"),
            KeySpec(KeyId.DIGIT_3, "3"),
            KeySpec(KeyId.SUB, "−", isTonal = true),
        ),
        listOf(
            KeySpec(
                KeyId.EQ,
                "=",
                variants = listOf(
                    KeyVariant("<", KeyId.LT),
                    KeyVariant("≤", KeyId.LE),
                    KeyVariant(">", KeyId.GT),
                    KeyVariant("≥", KeyId.GE),
                    KeyVariant("≠", KeyId.NEQ),
                ),
                isTonal = true,
            ),
            KeySpec(KeyId.DIGIT_0, "0"),
            KeySpec(KeyId.DECIMAL, ".", variants = listOf(KeyVariant(",", KeyId.COMMA))),
            KeySpec(KeyId.BACKSPACE, "⌫", variants = listOf(KeyVariant("AC", KeyId.CLEAR_ALL)), isTonal = true),
            KeySpec(KeyId.ADD, "+", isTonal = true),
        ),
    )

    val algebraGrid: List<List<KeySpec>> = listOf(
        listOf(
            KeySpec(KeyId.LT, "<", isTonal = true),
            KeySpec(KeyId.LE, "≤", isTonal = true),
            KeySpec(KeyId.GT, ">", isTonal = true),
            KeySpec(KeyId.GE, "≥", isTonal = true),
            KeySpec(KeyId.NEQ, "≠", isTonal = true),
        ),
        listOf(
            KeySpec(KeyId.ABS, "|□|", isTonal = true),
            KeySpec(KeyId.CUBE_ROOT, "∛□", isTonal = true),
            KeySpec(KeyId.NTH_ROOT, "ⁿ√□", isTonal = true),
            KeySpec(KeyId.POWER, "□ⁿ", isTonal = true),
            KeySpec(KeyId.FRACTION, "a/b", isTonal = true),
        ),
        listOf(
            KeySpec(KeyId.LN, "ln", isTonal = true),
            KeySpec(KeyId.LOG10, "log₁₀", isTonal = true),
            KeySpec(KeyId.LOG_BASE, "logₐ", isTonal = true),
            KeySpec(KeyId.SYSTEM_2, "{2×2", isTonal = true),
            KeySpec(KeyId.SYSTEM_3, "{3×3", isTonal = true),
        ),
        listOf(
            KeySpec(KeyId.VAR_A, "a"),
            KeySpec(KeyId.VAR_B, "b"),
            KeySpec(KeyId.VAR_C, "c"),
            KeySpec(KeyId.VAR_Y, "y"),
            KeySpec(KeyId.VAR_Z, "z"),
        ),
        listOf(
            KeySpec(KeyId.CONST_E, "e", isTonal = true),
            KeySpec(KeyId.CONST_PI, "π", isTonal = true),
            KeySpec(KeyId.CONST_INF, "∞", isTonal = true),
            KeySpec(KeyId.BACKSPACE, "⌫", isTonal = true),
            KeySpec(KeyId.EQ, "=", isTonal = true),
        ),
    )

    val abcGrid: List<List<KeySpec>> = listOf(
        listOf("a", "b", "c", "d", "f").map { variableKey(it) },
        listOf("g", "h", "k", "m", "n").map { variableKey(it) },
        listOf("p", "q", "r", "s", "t").map { variableKey(it) },
        listOf("u", "v", "w", "x", "y").map { variableKey(it) },
        listOf(
            variableKey("z"),
            KeySpec(KeyId.CONST_PI, "π", isTonal = true),
            KeySpec(KeyId.CONST_E, "e", isTonal = true),
            KeySpec(KeyId.BACKSPACE, "⌫", isTonal = true),
            KeySpec(KeyId.NEXT_SLOT, "↵", isTonal = true),
        ),
    )

    val calculusGrid: List<List<KeySpec>> = listOf(
        listOf(
            KeySpec(KeyId.SIN, "sin", isTonal = true),
            KeySpec(KeyId.COS, "cos", isTonal = true),
            KeySpec(KeyId.TAN, "tan", isTonal = true),
            KeySpec(KeyId.COT, "cot", isTonal = true),
            KeySpec(KeyId.CONST_PI, "π", isTonal = true),
        ),
        listOf(
            KeySpec(KeyId.DERIV, "d/dx", isTonal = true),
            KeySpec(KeyId.LIMIT, "lim", isTonal = true),
            KeySpec(KeyId.INTEGRAL, "∫", isTonal = true),
            KeySpec(KeyId.INTEGRAL_DEF, "∫ₐᵇ", isTonal = true),
            KeySpec(KeyId.CONST_INF, "∞", isTonal = true),
        ),
        listOf(
            KeySpec(KeyId.LN, "ln", isTonal = true),
            KeySpec(KeyId.CONST_E, "e", isTonal = true),
            KeySpec(KeyId.VAR_X, "x"),
            KeySpec(KeyId.VAR_T, "t"),
            KeySpec(KeyId.BACKSPACE, "⌫", isTonal = true),
        ),
    )

    private fun variableKey(letter: String): KeySpec {
        val id = when (letter) {
            "x" -> KeyId.VAR_X
            "y" -> KeyId.VAR_Y
            "z" -> KeyId.VAR_Z
            "a" -> KeyId.VAR_A
            "b" -> KeyId.VAR_B
            "c" -> KeyId.VAR_C
            "n" -> KeyId.VAR_N
            "t" -> KeyId.VAR_T
            else -> KeyId.VAR_X
        }
        return KeySpec(id, letter, customCommand = EditorCommand.InsertVariable(letter))
    }

    fun gridFor(tab: KeyboardTab): List<List<KeySpec>> = when (tab) {
        KeyboardTab.MAIN -> mainGrid
        KeyboardTab.ALGEBRA -> algebraGrid
        KeyboardTab.ABC -> abcGrid
        KeyboardTab.CALCULUS -> calculusGrid
    }

    fun allSpecs(): List<KeySpec> =
        (mainGrid + algebraGrid + calculusGrid).flatten()
}

sealed interface KeyAction {
    data class Tap(val keyId: KeyId) : KeyAction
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

            is KeyAction.LongPress -> {
                val spec = MathKeyboardLayouts.allSpecs().firstOrNull { it.keyId == action.keyId }
                val chosen = spec?.variants?.getOrNull(action.variantIndex)?.keyId ?: action.keyId
                state = MathEditorEngine.reduce(state, MathKeyboardLayouts.commandFor(chosen))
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

    fun longPress(keyId: KeyId, variantIndex: Int = 0): EditorState =
        dispatch(KeyAction.LongPress(keyId, variantIndex))

    fun capabilities(): ContextCapabilities = MathEditorEngine.capabilities(state)

    fun validation(): InputValidation = MathEditorEngine.validate(state)

    fun toProtocol(): String = ProtocolSerializer.serialize(state.root)

    /**
     * Executes a compact, whitespace-separated user scenario script for readable headless testing.
     *
     * Supported tokens:
     * - Digits & numbers: `0..9`, `25`, `3.14`
     * - Variables: `x`, `y`, `z`, `a`, `b`, `c`, `d`, `t`, `n`
     * - Constants: `pi`, `e`, `inf`, `i`
     * - Operators & relations: `+`, `-`, `*`, `div`, `=`, `<`, `<=`, `>`, `>=`, `!=`, `,`
     * - Templates: `/` (fraction), `sqrt`, `cbrt`, `nroot`, `^`, `sq`, `cube`, `inv`, `(`, `)`, `abs`, `ln`, `log10`, `log`, `sys2`, `sys3`, `sin`, `cos`, `tan`, `deriv`, `lim`, `int`, `intdef`
     * - Navigation: `left`/`<-`, `right`/`->`, `up`, `down`, `home`, `end`, `next`
     * - Selection & restructuring: `sel_left`, `sel_right`, `expand`, `shrink`, `select_slot`, `clear_sel`, `slurp`, `unwrap`, `to_cbrt`, `to_sqrt`, `swap_frac`, `add_row`, `rm_row`, `cut`, `copy`, `paste`
     * - Editing: `bs` (backspace), `del`, `clear`, `undo`, `redo`
     * - Wraps: `wrap_frac`, `wrap_sqrt`, `wrap_cbrt`, `wrap_nroot`, `wrap_pow`, `wrap_sq`, `wrap_parens`, `wrap_abs`
     * - Long-press simulation: `lp:sqrt:0` (long-press `SQRT`, variant 0 -> `CUBE_ROOT`)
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
        if (tok.startsWith("paste_text:")) {
            dispatch(EditorCommand.PasteText(tok.removePrefix("paste_text:")))
            return
        }
        when (tok) {
            "+" -> tap(KeyId.ADD)
            "-", "−" -> tap(KeyId.SUB)
            "*", "×", "·" -> tap(KeyId.MUL)
            "div", "÷" -> tap(KeyId.DIV_OP)
            "/" , "frac" -> tap(KeyId.FRACTION)
            "=" -> tap(KeyId.EQ)
            "<" -> tap(KeyId.LT)
            "<=", "≤" -> tap(KeyId.LE)
            ">" -> tap(KeyId.GT)
            ">=", "≥" -> tap(KeyId.GE)
            "!=", "≠" -> tap(KeyId.NEQ)
            "," -> tap(KeyId.COMMA)
            "." -> tap(KeyId.DECIMAL)
            "(" -> tap(KeyId.LPAREN)
            ")" -> tap(KeyId.RPAREN)
            "sqrt" -> tap(KeyId.SQRT)
            "cbrt" -> tap(KeyId.CUBE_ROOT)
            "nroot" -> tap(KeyId.NTH_ROOT)
            "^", "pow" -> tap(KeyId.POWER)
            "sq" -> tap(KeyId.SQUARE)
            "cube" -> tap(KeyId.CUBE)
            "inv" -> tap(KeyId.RECIPROCAL)
            "abs" -> tap(KeyId.ABS)
            "ln" -> tap(KeyId.LN)
            "log10" -> tap(KeyId.LOG10)
            "log" -> tap(KeyId.LOG_BASE)
            "sys2" -> tap(KeyId.SYSTEM_2)
            "sys3" -> tap(KeyId.SYSTEM_3)
            "sin" -> tap(KeyId.SIN)
            "cos" -> tap(KeyId.COS)
            "tan" -> tap(KeyId.TAN)
            "deriv" -> tap(KeyId.DERIV)
            "lim" -> tap(KeyId.LIMIT)
            "int" -> tap(KeyId.INTEGRAL)
            "intdef" -> tap(KeyId.INTEGRAL_DEF)
            "pi" -> tap(KeyId.CONST_PI)
            "e" -> tap(KeyId.CONST_E)
            "inf" -> tap(KeyId.CONST_INF)
            "i" -> tap(KeyId.CONST_I)

            "left", "<-" -> dispatch(EditorCommand.MoveLeft)
            "right", "->" -> dispatch(EditorCommand.MoveRight)
            "up" -> dispatch(EditorCommand.MoveUp)
            "down" -> dispatch(EditorCommand.MoveDown)
            "home" -> dispatch(EditorCommand.MoveToStart)
            "end" -> dispatch(EditorCommand.MoveToEnd)
            "next" -> dispatch(EditorCommand.JumpNextSlot)

            "sel_left" -> dispatch(EditorCommand.SelectLeft)
            "sel_right" -> dispatch(EditorCommand.SelectRight)
            "expand" -> dispatch(EditorCommand.ExpandSelection)
            "shrink" -> dispatch(EditorCommand.ShrinkSelection)
            "select_slot" -> dispatch(EditorCommand.SelectSlot)
            "clear_sel" -> dispatch(EditorCommand.ClearSelection)

            "slurp" -> dispatch(EditorCommand.SlurpRight)
            "unwrap" -> dispatch(EditorCommand.UnwrapCurrent)
            "to_cbrt" -> dispatch(EditorCommand.ConvertSqrtToNthRoot("3"))
            "to_sqrt" -> dispatch(EditorCommand.ConvertNthRootToSqrt)
            "swap_frac" -> dispatch(EditorCommand.SwapFraction)
            "add_row" -> dispatch(EditorCommand.AddSystemRow)
            "rm_row" -> dispatch(EditorCommand.RemoveSystemRow)
            "cut" -> dispatch(EditorCommand.Cut)
            "copy" -> dispatch(EditorCommand.Copy)
            "paste" -> dispatch(EditorCommand.Paste)

            "wrap_frac" -> dispatch(EditorCommand.WrapWith(WrapKind.FRACTION))
            "wrap_sqrt" -> dispatch(EditorCommand.WrapWith(WrapKind.SQRT))
            "wrap_cbrt" -> dispatch(EditorCommand.WrapWith(WrapKind.CUBE_ROOT))
            "wrap_nroot" -> dispatch(EditorCommand.WrapWith(WrapKind.NTH_ROOT))
            "wrap_pow" -> dispatch(EditorCommand.WrapWith(WrapKind.POWER))
            "wrap_sq" -> dispatch(EditorCommand.WrapWith(WrapKind.SQUARE))
            "wrap_parens" -> dispatch(EditorCommand.WrapWith(WrapKind.PARENS))
            "wrap_abs" -> dispatch(EditorCommand.WrapWith(WrapKind.ABS))

            "bs" -> dispatch(EditorCommand.Backspace)
            "del" -> dispatch(EditorCommand.DeleteForward)
            "clear" -> dispatch(EditorCommand.ClearAll)
            "undo" -> dispatch(EditorCommand.Undo)
            "redo" -> dispatch(EditorCommand.Redo)

            else -> {
                if (tok.all { it.isDigit() || it == '.' }) {
                    for (ch in tok) {
                        if (ch == '.') dispatch(EditorCommand.InsertDecimal)
                        else dispatch(EditorCommand.InsertDigit(ch))
                    }
                } else if (tok.length == 1 && tok[0].isLetter()) {
                    dispatch(EditorCommand.InsertVariable(tok))
                } else {
                    error("Unknown headless script token: '$tok'")
                }
            }
        }
    }

    private fun parseKeyToken(name: String): KeyId = when (name.lowercase()) {
        "sqrt" -> KeyId.SQRT
        "sq" -> KeyId.SQUARE
        "frac", "/" -> KeyId.FRACTION
        "x" -> KeyId.VAR_X
        "pi" -> KeyId.CONST_PI
        "pow", "^" -> KeyId.POWER
        "=" -> KeyId.EQ
        "bs" -> KeyId.BACKSPACE
        else -> KeyId.valueOf(name.uppercase())
    }

    /**
     * Renders a deterministic, human-readable snapshot of the AST with `|` for cursor and `[...]` for selection.
     */
    fun toDebugTree(): String {
        val range = TreeOps.normalizeSelection(state.root, state.selection)
        return renderRowDebug(state.root, SlotPath(), range)
    }

    private fun renderRowDebug(
        row: RowNode,
        path: SlotPath,
        sel: org.rustmath.editor.model.NormalizedRange,
    ): String {
        val sb = StringBuilder()
        val isSelRow = sel.path == path
        for (i in 0..row.size) {
            if (isSelRow && sel.isEmpty && sel.start == i) sb.append('|')
            if (isSelRow && !sel.isEmpty && sel.start == i) sb.append('[')
            if (isSelRow && !sel.isEmpty && sel.end == i) sb.append(']')
            if (i < row.size) {
                sb.append(renderNodeDebug(row.children[i], path, i, sel))
            }
        }
        return sb.toString()
    }

    private fun renderNodeDebug(
        node: MathNode,
        parentPath: SlotPath,
        idx: Int,
        sel: org.rustmath.editor.model.NormalizedRange,
    ): String = when (node) {
        is MathNode.Token -> node.text
        is MathNode.Fraction ->
            "Frac(${renderRowDebug(node.num, parentPath.child(idx, 0), sel)}, ${renderRowDebug(node.den, parentPath.child(idx, 1), sel)})"

        is MathNode.Power ->
            "Pow(${renderRowDebug(node.base, parentPath.child(idx, 0), sel)}, ${renderRowDebug(node.exp, parentPath.child(idx, 1), sel)})"

        is MathNode.Sqrt ->
            "Sqrt(${renderRowDebug(node.radicand, parentPath.child(idx, 0), sel)})"

        is MathNode.NthRoot ->
            "Root(${renderRowDebug(node.degree, parentPath.child(idx, 0), sel)}, ${renderRowDebug(node.radicand, parentPath.child(idx, 1), sel)})"

        is MathNode.Abs ->
            "Abs(${renderRowDebug(node.inner, parentPath.child(idx, 0), sel)})"

        is MathNode.Parens ->
            "(${renderRowDebug(node.inner, parentPath.child(idx, 0), sel)})"

        is MathNode.FuncCall -> {
            val args = node.args.mapIndexed { s, r -> renderRowDebug(r, parentPath.child(idx, s), sel) }.joinToString(", ")
            "${node.name}($args)"
        }

        is MathNode.SystemNode -> {
            val rows = node.rows.mapIndexed { s, r -> renderRowDebug(r, parentPath.child(idx, s), sel) }.joinToString("; ")
            "Sys($rows)"
        }

        is MathNode.DerivNode ->
            "Deriv(${renderRowDebug(node.body, parentPath.child(idx, 0), sel)}, ${renderRowDebug(node.variable, parentPath.child(idx, 1), sel)})"

        is MathNode.LimitNode ->
            "Lim(${renderRowDebug(node.variable, parentPath.child(idx, 0), sel)}->${renderRowDebug(node.target, parentPath.child(idx, 1), sel)}, ${renderRowDebug(node.body, parentPath.child(idx, 2), sel)})"

        is MathNode.IntegralNode ->
            "Int(${renderRowDebug(node.body, parentPath.child(idx, if (node.isDefinite) 2 else 0), sel)})"
    }
}
