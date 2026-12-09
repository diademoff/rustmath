package org.rustmath.editor.headless

import org.rustmath.editor.engine.EditorCommand
import org.rustmath.editor.model.BinomKind
import org.rustmath.editor.model.LimitDirection

enum class KeyboardTab {
    MAIN,
    FUNCTIONS,
    ABC,
}

enum class KeyStyle {
    DIGIT,
    MATH,
    OPERATOR,
    ACTION,
}

enum class KeyId {
    DIGIT_0, DIGIT_1, DIGIT_2, DIGIT_3, DIGIT_4,
    DIGIT_5, DIGIT_6, DIGIT_7, DIGIT_8, DIGIT_9,
    DECIMAL, COMMA,

    VAR_X, VAR_Y, VAR_Z, VAR_A, VAR_B, VAR_C, VAR_N, VAR_T, VAR_CUSTOM,
    CONST_PI, CONST_E, CONST_I, CONST_INF,

    ADD, SUB, MUL, DIV_OP,
    EQ, NEQ, LT, LE, GT, GE,

    LPAREN, RPAREN, FRACTION, MIXED_FRACTION, SQRT, CUBE_ROOT, NTH_ROOT,
    SQUARE, POWER, CUBE, RECIPROCAL, ABS,
    LN, EXP_E, LOG10, LOG2, LOG_BASE,
    SYSTEM_2, SYSTEM_3,
    SIN, COS, TAN, COT, SEC, CSC,
    ASIN, ACOS, ATAN, ACOT,
    SINH, COSH, TANH,
    FACTORIAL, DEGREE, CHOOSE, PERMUTATION,
    REAL_PART, IMAG_PART, CONJUGATE,
    DERIV, NTH_DERIV, PRIME, DOUBLE_PRIME,
    LIMIT, LIMIT_LEFT, LIMIT_RIGHT,
    INTEGRAL, INTEGRAL_DEF, SIGMA,
    MATRIX_2X2, DET, SUBSCRIPT,

    SHIFT, LEFT, RIGHT, UP, DOWN, NEXT_SLOT,
    BACKSPACE, DELETE_FORWARD, CLEAR_ALL,
    UNDO, REDO,
    EXPAND_SELECTION, SHRINK_SELECTION, SELECT_SLOT,
    SLURP_RIGHT, UNWRAP, SWAP_FRACTION, CONVERT_TO_CBRT,
    CUT, COPY, PASTE,
}

data class KeyVariant(
    val label: String,
    val keyId: KeyId,
    val customCommand: EditorCommand? = null,
    val contentDescription: String = label,
) {
    fun command(): EditorCommand = customCommand ?: KeyCommands.commandFor(keyId)
}

data class KeySpec(
    val keyId: KeyId,
    val label: String,
    val flickUp: KeyVariant? = null,
    val variants: List<KeyVariant> = emptyList(),
    val style: KeyStyle = KeyStyle.MATH,
    val weight: Float = 1f,
    val customCommand: EditorCommand? = null,
    val contentDescription: String = label,
    val autoReturnSheet: Boolean = true,
) {
    fun primaryCommand(): EditorCommand = customCommand ?: KeyCommands.commandFor(keyId)

    /** Variants exposed on long-press: explicit [variants] when present, else [flickUp]. */
    fun longPressVariants(): List<KeyVariant> =
        if (variants.isNotEmpty()) variants else listOfNotNull(flickUp)
}

/**
 * Row wrapper supporting optional centered horizontal spacer weights (used by 9- and 7-key QWERTY rows)
 * so all 3 keyboard sheets maintain identical pixel height and zero dead gaps.
 */
data class KeyRowSpec(
    val keys: List<KeySpec>,
    val horizontalPadWeight: Float = 0f,
)

internal object KeyCommands {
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
        KeyId.VAR_CUSTOM -> error("VAR_CUSTOM must specify customCommand")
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
        else -> templateCommandFor(keyId)
    }

    private fun templateCommandFor(keyId: KeyId): EditorCommand = when (keyId) {
        KeyId.LPAREN -> EditorCommand.InsertParens
        KeyId.RPAREN -> EditorCommand.InsertRightParen
        KeyId.FRACTION -> EditorCommand.InsertFraction
        KeyId.MIXED_FRACTION -> EditorCommand.InsertMixedFraction
        KeyId.SQRT -> EditorCommand.InsertSqrt
        KeyId.CUBE_ROOT -> EditorCommand.InsertCubeRoot
        KeyId.NTH_ROOT -> EditorCommand.InsertNthRoot
        KeyId.SQUARE -> EditorCommand.InsertSquare
        KeyId.POWER -> EditorCommand.InsertPower
        KeyId.CUBE -> EditorCommand.InsertCube
        KeyId.RECIPROCAL -> EditorCommand.InsertReciprocal
        KeyId.ABS -> EditorCommand.InsertAbs
        KeyId.LN -> EditorCommand.InsertFunction("ln", 1)
        KeyId.EXP_E -> EditorCommand.InsertExpE
        KeyId.LOG10 -> EditorCommand.InsertFunction("log10", 1)
        KeyId.LOG2 -> EditorCommand.InsertLog2
        KeyId.LOG_BASE -> EditorCommand.InsertFunction("log", 2)
        KeyId.SYSTEM_2 -> EditorCommand.InsertSystem(2)
        KeyId.SYSTEM_3 -> EditorCommand.InsertSystem(3)
        KeyId.SIN -> EditorCommand.InsertFunction("sin", 1)
        KeyId.COS -> EditorCommand.InsertFunction("cos", 1)
        KeyId.TAN -> EditorCommand.InsertFunction("tan", 1)
        KeyId.COT -> EditorCommand.InsertFunction("cot", 1)
        KeyId.SEC -> EditorCommand.InsertFunction("sec", 1)
        KeyId.CSC -> EditorCommand.InsertFunction("csc", 1)
        KeyId.ASIN -> EditorCommand.InsertFunction("asin", 1)
        KeyId.ACOS -> EditorCommand.InsertFunction("acos", 1)
        KeyId.ATAN -> EditorCommand.InsertFunction("atan", 1)
        KeyId.ACOT -> EditorCommand.InsertFunction("acot", 1)
        KeyId.SINH -> EditorCommand.InsertFunction("sinh", 1)
        KeyId.COSH -> EditorCommand.InsertFunction("cosh", 1)
        KeyId.TANH -> EditorCommand.InsertFunction("tanh", 1)
        KeyId.FACTORIAL -> EditorCommand.InsertPostfix("!")
        KeyId.DEGREE -> EditorCommand.InsertPostfix("°")
        KeyId.CHOOSE -> EditorCommand.InsertBinom(BinomKind.CHOOSE)
        KeyId.PERMUTATION -> EditorCommand.InsertBinom(BinomKind.PERMUTATION)
        KeyId.REAL_PART -> EditorCommand.InsertFunction("real", 1)
        KeyId.IMAG_PART -> EditorCommand.InsertFunction("imag", 1)
        KeyId.CONJUGATE -> EditorCommand.InsertFunction("conj", 1)
        KeyId.DERIV -> EditorCommand.InsertDerivative
        KeyId.NTH_DERIV -> EditorCommand.InsertNthDerivative
        KeyId.PRIME -> EditorCommand.InsertPostfix("′")
        KeyId.DOUBLE_PRIME -> EditorCommand.InsertPostfix("″")
        KeyId.LIMIT -> EditorCommand.InsertLimit(LimitDirection.BOTH)
        KeyId.LIMIT_LEFT -> EditorCommand.InsertLimit(LimitDirection.LEFT)
        KeyId.LIMIT_RIGHT -> EditorCommand.InsertLimit(LimitDirection.RIGHT)
        KeyId.INTEGRAL -> EditorCommand.InsertIntegral(definite = false)
        KeyId.INTEGRAL_DEF -> EditorCommand.InsertIntegral(definite = true)
        KeyId.SIGMA -> EditorCommand.InsertSigma
        KeyId.MATRIX_2X2 -> EditorCommand.InsertMatrix2x2
        KeyId.DET -> EditorCommand.InsertFunction("det", 1)
        KeyId.SUBSCRIPT -> EditorCommand.InsertSubscript
        else -> navCommandFor(keyId)
    }

    private fun navCommandFor(keyId: KeyId): EditorCommand = when (keyId) {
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
        KeyId.SHIFT -> error("SHIFT is handled by sheet state machine, not EditorCommand")
        else -> error("Unhandled KeyId in KeyCommands: $keyId")
    }
}
