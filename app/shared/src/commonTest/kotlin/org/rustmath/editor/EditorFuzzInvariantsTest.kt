package org.rustmath.editor

import kotlinx.serialization.encodeToString
import org.rustmath.editor.analysis.RowAnalyzer
import org.rustmath.editor.engine.EditorCommand
import org.rustmath.editor.engine.MathEditorEngine
import org.rustmath.editor.engine.WrapKind
import org.rustmath.editor.io.ProtocolSerializer
import org.rustmath.editor.io.TextToAstParser
import org.rustmath.editor.model.BinomKind
import org.rustmath.editor.model.EditorSnapshot
import org.rustmath.editor.model.EditorState
import org.rustmath.editor.model.InputValidation
import org.rustmath.editor.model.LimitDirection
import org.rustmath.editor.model.TreeOps
import org.rustmath.model.SolverJson
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class EditorFuzzInvariantsTest {
    private val commandPool: List<EditorCommand> = listOf(
        EditorCommand.InsertDigit('1'),
        EditorCommand.InsertDigit('2'),
        EditorCommand.InsertDigit('3'),
        EditorCommand.InsertDecimal,
        EditorCommand.InsertVariable("x"),
        EditorCommand.InsertVariable("y"),
        EditorCommand.InsertVariable("a"),
        EditorCommand.InsertConstant("π"),
        EditorCommand.InsertConstant("e"),
        EditorCommand.InsertOperator("+"),
        EditorCommand.InsertOperator("−"),
        EditorCommand.InsertOperator("·"),
        EditorCommand.InsertRelation("="),
        EditorCommand.InsertRelation("<"),
        EditorCommand.InsertFraction,
        EditorCommand.InsertFractionLinear,
        EditorCommand.InsertSqrt,
        EditorCommand.InsertCubeRoot,
        EditorCommand.InsertNthRoot,
        EditorCommand.InsertPower,
        EditorCommand.InsertPowerLinear,
        EditorCommand.InsertSquare,
        EditorCommand.InsertSubscript,
        EditorCommand.InsertSubscriptLinear,
        EditorCommand.SpaceKey,
        EditorCommand.HardwareTypeChar('s'),
        EditorCommand.HardwareTypeChar('q'),
        EditorCommand.HardwareTypeChar('r'),
        EditorCommand.HardwareTypeChar('t'),
        EditorCommand.HardwareTypeChar('i'),
        EditorCommand.HardwareTypeChar('n'),
        EditorCommand.HardwareTypeChar('('),
        EditorCommand.HardwareTypeChar(')'),
        EditorCommand.HardwareTypeChar('^'),
        EditorCommand.HardwareTypeChar('/'),
        EditorCommand.HardwareTypeChar('='),
        EditorCommand.InsertPostfix("!"),
        EditorCommand.InsertPostfix("′"),
        EditorCommand.InsertPostfix("°"),
        EditorCommand.InsertParens,
        EditorCommand.InsertRightParen,
        EditorCommand.InsertAbs,
        EditorCommand.InsertFunction("ln", 1),
        EditorCommand.InsertFunction("log", 2),
        EditorCommand.InsertDerivative,
        EditorCommand.InsertNthDerivative,
        EditorCommand.InsertLimit(LimitDirection.BOTH),
        EditorCommand.InsertLimit(LimitDirection.RIGHT),
        EditorCommand.InsertSigma,
        EditorCommand.InsertBinom(BinomKind.CHOOSE),
        EditorCommand.InsertBinom(BinomKind.PERMUTATION),
        EditorCommand.InsertMatrix2x2,
        EditorCommand.InsertSystem(2),
        EditorCommand.InsertIntegral(definite = false),
        EditorCommand.InsertIntegral(definite = true),
        EditorCommand.MoveLeft,
        EditorCommand.MoveRight,
        EditorCommand.MoveUp,
        EditorCommand.MoveDown,
        EditorCommand.JumpNextSlot,
        EditorCommand.SelectLeft,
        EditorCommand.SelectRight,
        EditorCommand.ExpandSelection,
        EditorCommand.ShrinkSelection,
        EditorCommand.SelectSlot,
        EditorCommand.SlurpRight,
        EditorCommand.UnwrapCurrent,
        EditorCommand.ConvertSqrtToNthRoot("3"),
        EditorCommand.ConvertNthRootToSqrt,
        EditorCommand.ToggleRootDegree,
        EditorCommand.ToggleIntegralBounds,
        EditorCommand.SwapFraction,
        EditorCommand.AddSystemRow(),
        EditorCommand.RemoveSystemRow,
        EditorCommand.AddMatrixRow(),
        EditorCommand.AddMatrixCol(),
        EditorCommand.RemoveMatrixRow,
        EditorCommand.RemoveMatrixCol,
        EditorCommand.Cut,
        EditorCommand.Copy,
        EditorCommand.Paste,
        EditorCommand.WrapWith(WrapKind.CUBE_ROOT),
        EditorCommand.WrapWith(WrapKind.FRACTION),
        EditorCommand.Backspace,
        EditorCommand.DeleteForward,
        EditorCommand.Undo,
        EditorCommand.Redo,
    )

    private fun isNavOrSelectionOnly(cmd: EditorCommand): Boolean = when (cmd) {
        is EditorCommand.MoveLeft,
        is EditorCommand.MoveUp,
        is EditorCommand.MoveDown,
        is EditorCommand.MoveToStart,
        is EditorCommand.MoveToEnd,
        is EditorCommand.JumpNextSlot,
        is EditorCommand.TapSlot,
        is EditorCommand.SelectLeft,
        is EditorCommand.SelectRight,
        is EditorCommand.ExpandSelection,
        is EditorCommand.ShrinkSelection,
        is EditorCommand.SelectSlot,
        is EditorCommand.SelectAll,
        is EditorCommand.ClearSelection,
        is EditorCommand.Copy,
        -> true

        else -> false
    }

    @Test
    fun fuzz1200RandomEditingSessionsPreserveAllV2Invariants() {
        val rng = Random(seed = 0x52555354L)
        repeat(1_200) { sessionIdx ->
            var state = EditorState.EMPTY
            val steps = 35 + rng.nextInt(30)
            repeat(steps) { stepIdx ->
                val cmd = commandPool[rng.nextInt(commandPool.size)]
                val beforeRoot = state.root
                val beforeUndoDepth = state.undoStack.size
                val next = MathEditorEngine.reduce(state, cmd)

                // Invariant 1: Cursor and selection are always valid inside `next.root`, and collapsed
                // caret never parks inside a prefix head's forbidden dead zone (`sin|(` / `log|_2`).
                val focusRow = TreeOps.rowAt(next.root, next.selection.focus.path)
                val anchorRow = TreeOps.rowAt(next.root, next.selection.anchor.path)
                assertNotNull(focusRow, "Invalid focus path at session=$sessionIdx step=$stepIdx cmd=$cmd")
                assertNotNull(anchorRow, "Invalid anchor path at session=$sessionIdx step=$stepIdx cmd=$cmd")
                assertTrue(next.selection.focus.index in 0..focusRow.size)
                assertTrue(next.selection.anchor.index in 0..anchorRow.size)
                if (next.selection.isCollapsed) {
                    val forbidden = RowAnalyzer.analyze(focusRow).forbiddenCaretIndices
                    assertTrue(
                        next.selection.focus.index !in forbidden,
                        "Collapsed caret parked in forbidden dead zone ${next.selection.focus.index} at session=$sessionIdx step=$stepIdx cmd=$cmd",
                    )
                }

                // Invariant 2: Normalized selection is always valid
                val norm = TreeOps.normalizeSelection(next.root, next.selection)
                val normRow = assertNotNull(TreeOps.rowAt(next.root, norm.path))
                assertTrue(norm.start in 0..normRow.size)
                assertTrue(norm.end in norm.start..normRow.size)

                // Invariant 3: RowAnalyzer, capabilities, validation, serialize, and parse∘serialize never throw
                RowAnalyzer.analyze(next.root)
                MathEditorEngine.capabilities(next)
                val validation = ProtocolSerializer.validate(next.root)
                ProtocolSerializer.serialize(next.root)
                if (validation is InputValidation.Ready) {
                    val reparsed = TextToAstParser.parse(validation.protocol)
                    RowAnalyzer.analyze(reparsed)
                    ProtocolSerializer.serialize(reparsed)
                }

                // Invariant 4: Content mutations undo back to `beforeRoot`; pure nav never pushes undo.
                // `MoveRight` and `SpaceKey` only push undo when they materialize a ghost `)` (`next.root != beforeRoot`).
                if (isNavOrSelectionOnly(cmd) ||
                    ((cmd is EditorCommand.MoveRight || cmd is EditorCommand.SpaceKey) && next.root == beforeRoot)
                ) {
                    assertEquals(beforeUndoDepth, next.undoStack.size, "Nav cmd=$cmd polluted undo stack")
                } else if (cmd !is EditorCommand.Undo && cmd !is EditorCommand.Redo && next.root != beforeRoot) {
                    if (next.undoStack.size > beforeUndoDepth || beforeUndoDepth == EditorState.MAX_UNDO_DEPTH) {
                        val undone = MathEditorEngine.reduce(next, EditorCommand.Undo)
                        assertEquals(
                            beforeRoot,
                            undone.root,
                            "Undo failed to restore root at session=$sessionIdx step=$stepIdx cmd=$cmd",
                        )
                    }
                }
                state = next
            }

            // Invariant 5: Final snapshot JSON-serializes cleanly
            val snap = state.snapshot()
            val decoded = SolverJson.codec.decodeFromString<EditorSnapshot>(SolverJson.codec.encodeToString(snap))
            assertEquals(snap, decoded)
        }
    }
}
