package org.rustmath.editor

import kotlinx.serialization.encodeToString
import org.rustmath.editor.engine.EditorCommand
import org.rustmath.editor.engine.MathEditorEngine
import org.rustmath.editor.engine.WrapKind
import org.rustmath.editor.io.ProtocolSerializer
import org.rustmath.editor.model.EditorSnapshot
import org.rustmath.editor.model.EditorState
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
        EditorCommand.InsertSqrt,
        EditorCommand.InsertCubeRoot,
        EditorCommand.InsertNthRoot,
        EditorCommand.InsertPower,
        EditorCommand.InsertSquare,
        EditorCommand.InsertParens,
        EditorCommand.InsertRightParen,
        EditorCommand.InsertAbs,
        EditorCommand.InsertFunction("ln", 1),
        EditorCommand.InsertFunction("log", 2),
        EditorCommand.InsertSystem(2),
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
        EditorCommand.SwapFraction,
        EditorCommand.AddSystemRow,
        EditorCommand.RemoveSystemRow,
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

    @Test
    fun fuzz1000RandomEditingSessionsPreserveAllInvariants() {
        val rng = Random(seed = 0x52555354L)
        repeat(1_000) { sessionIdx ->
            var state = EditorState.EMPTY
            val steps = 35 + rng.nextInt(30)
            repeat(steps) { stepIdx ->
                val cmd = commandPool[rng.nextInt(commandPool.size)]
                val beforeRoot = state.root
                val next = MathEditorEngine.reduce(state, cmd)

                // Invariant 1: Cursor and selection are always valid inside `next.root`
                val focusRow = TreeOps.rowAt(next.root, next.selection.focus.path)
                val anchorRow = TreeOps.rowAt(next.root, next.selection.anchor.path)
                assertNotNull(focusRow, "Invalid focus path at session=$sessionIdx step=$stepIdx cmd=$cmd")
                assertNotNull(anchorRow, "Invalid anchor path at session=$sessionIdx step=$stepIdx cmd=$cmd")
                assertTrue(next.selection.focus.index in 0..focusRow.size)
                assertTrue(next.selection.anchor.index in 0..anchorRow.size)

                // Invariant 2: Normalized selection is always valid
                val norm = TreeOps.normalizeSelection(next.root, next.selection)
                val normRow = assertNotNull(TreeOps.rowAt(next.root, norm.path))
                assertTrue(norm.start in 0..normRow.size)
                assertTrue(norm.end in norm.start..normRow.size)

                // Invariant 3: Capabilities and validation never throw
                MathEditorEngine.capabilities(next)
                ProtocolSerializer.validate(next.root)

                // Invariant 4: Any content mutation can be immediately undone back to `beforeRoot`
                if (cmd !is EditorCommand.Undo && cmd !is EditorCommand.Redo && next.root != beforeRoot) {
                    val undone = MathEditorEngine.reduce(next, EditorCommand.Undo)
                    assertEquals(
                        beforeRoot,
                        undone.root,
                        "Undo failed to restore root at session=$sessionIdx step=$stepIdx cmd=$cmd",
                    )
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
