package org.rustmath.editor.engine

import org.rustmath.editor.model.BinomKind
import org.rustmath.editor.model.Cursor
import org.rustmath.editor.model.LimitDirection
import org.rustmath.editor.model.NormalizedRange
import org.rustmath.editor.model.RowNode
import org.rustmath.editor.model.SlotPath

/**
 * Explicit structural target locating a node (`nodeIndex`) inside its enclosing row (`parentPath`).
 */
data class NodeTarget(
    val parentPath: SlotPath,
    val nodeIndex: Int,
)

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
    data object InsertFractionLinear : EditorCommand
    data object InsertMixedFraction : EditorCommand
    data object InsertSqrt : EditorCommand
    data object InsertCubeRoot : EditorCommand
    data object InsertNthRoot : EditorCommand
    data object InsertPower : EditorCommand
    data object InsertPowerLinear : EditorCommand
    data object InsertSquare : EditorCommand
    data object InsertCube : EditorCommand
    data object InsertReciprocal : EditorCommand
    data object InsertParens : EditorCommand
    data object InsertRightParen : EditorCommand
    data object InsertAbs : EditorCommand
    data class InsertFunction(val name: String, val argCount: Int = 1) : EditorCommand
    data class InsertPostfixFunction(val name: String) : EditorCommand
    data class InsertPostfix(val symbol: String) : EditorCommand
    data class InsertBinom(val kind: BinomKind) : EditorCommand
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
    data object InsertSubscriptLinear : EditorCommand
    data object SpaceKey : EditorCommand
    data class HardwareTypeChar(val ch: Char) : EditorCommand

    data class WrapWith(val kind: WrapKind) : EditorCommand
    data object SlurpRight : EditorCommand
    data object UnwrapCurrent : EditorCommand
    data class ConvertSqrtToNthRoot(val defaultDegree: String = "3") : EditorCommand
    data object ConvertNthRootToSqrt : EditorCommand
    data object ToggleRootDegree : EditorCommand
    data object ToggleIntegralBounds : EditorCommand
    data object SwapFraction : EditorCommand
    data class AddSystemRow(val target: NodeTarget? = null) : EditorCommand
    data object RemoveSystemRow : EditorCommand
    data class AddMatrixRow(val target: NodeTarget? = null) : EditorCommand
    data class AddMatrixCol(val target: NodeTarget? = null) : EditorCommand
    data object RemoveMatrixRow : EditorCommand
    data object RemoveMatrixCol : EditorCommand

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
    data object SelectAll : EditorCommand
    data class SetBalancedSelection(val anchor: Cursor, val focus: Cursor) : EditorCommand
    data object ClearSelection : EditorCommand

    data class MoveRange(val from: NormalizedRange, val to: Cursor) : EditorCommand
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
