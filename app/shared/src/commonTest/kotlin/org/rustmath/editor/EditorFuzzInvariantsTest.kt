package org.rustmath.editor

import kotlinx.serialization.encodeToString
import org.rustmath.editor.analysis.RowAnalyzer
import org.rustmath.editor.engine.EditorCommand
import org.rustmath.editor.engine.MathEditorEngine
import org.rustmath.editor.engine.OptionalSlotNormalizer
import org.rustmath.editor.engine.WrapKind
import org.rustmath.editor.io.ProtocolSerializer
import org.rustmath.editor.io.TextToAstParser
import org.rustmath.editor.model.BinomKind
import org.rustmath.editor.model.Cursor
import org.rustmath.editor.model.EditorSnapshot
import org.rustmath.editor.model.EditorState
import org.rustmath.editor.model.InputValidation
import org.rustmath.editor.model.LimitDirection
import org.rustmath.editor.model.SlotPath
import org.rustmath.editor.model.TreeOps
import org.rustmath.editor.model.UndoGroupKind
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
        is EditorCommand.SetBalancedSelection,
        is EditorCommand.ClearSelection,
        is EditorCommand.Copy,
        -> true

        else -> false
    }

    private fun isCoalescableCommand(cmd: EditorCommand): Boolean = when (cmd) {
        is EditorCommand.InsertDigit,
        is EditorCommand.InsertVariable,
        -> true

        is EditorCommand.HardwareTypeChar -> cmd.ch.isDigit() || cmd.ch in 'a'..'z' || cmd.ch in 'A'..'Z'
        else -> false
    }

    private fun collectSlotPaths(row: org.rustmath.editor.model.RowNode, path: SlotPath, out: MutableList<Pair<SlotPath, Int>>) {
        out.add(path to row.size)
        for ((idx, child) in row.children.withIndex()) {
            for (slotIdx in child.activeSlotIndices()) {
                collectSlotPaths(child.slotAt(slotIdx), path.child(idx, slotIdx), out)
            }
        }
    }

    @Test
    fun fuzz1200RandomEditingSessionsPreserveAllV2Invariants() {
        val rng = Random(seed = 0x52555354L)
        repeat(1_200) { sessionIdx ->
            var state = EditorState.EMPTY
            val steps = 35 + rng.nextInt(30)
            repeat(steps) { stepIdx ->
                val cmd = if (rng.nextInt(20) == 0 && state.hasSelection) {
                    val normSel = TreeOps.normalizeSelection(state.root, state.selection)
                    val slots = mutableListOf<Pair<SlotPath, Int>>()
                    collectSlotPaths(state.root, SlotPath(), slots)
                    val (targetPath, targetSize) = slots[rng.nextInt(slots.size)]
                    EditorCommand.MoveRange(normSel, Cursor(targetPath, rng.nextInt(targetSize + 1)))
                } else if (rng.nextInt(25) == 0 && !state.root.isEmpty) {
                    val slots = mutableListOf<Pair<SlotPath, Int>>()
                    collectSlotPaths(state.root, SlotPath(), slots)
                    val (pA, szA) = slots[rng.nextInt(slots.size)]
                    val (pB, szB) = slots[rng.nextInt(slots.size)]
                    EditorCommand.SetBalancedSelection(
                        Cursor(pA, rng.nextInt(szA + 1)),
                        Cursor(pB, rng.nextInt(szB + 1)),
                    )
                } else {
                    commandPool[rng.nextInt(commandPool.size)]
                }
                val beforeRoot = state.root
                val beforeUndoDepth = state.undoStack.size
                val beforeUndoTop = state.undoStack.lastOrNull()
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

                // Invariant 4: Non-coalesced content mutations MUST push undo and restore `beforeRoot`;
                // coalesced digit/letter runs keep stack depth unchanged and undo to the pre-run snapshot;
                // pure nav never pushes undo.
                val isPureNavOrBlurOnly = isNavOrSelectionOnly(cmd) ||
                    ((cmd is EditorCommand.MoveRight || cmd is EditorCommand.SpaceKey) &&
                        next.root == OptionalSlotNormalizer.normalizeOnBlur(beforeRoot, next.selection))
                if (isPureNavOrBlurOnly) {
                    assertEquals(beforeUndoDepth, next.undoStack.size, "Nav cmd=$cmd polluted undo stack")
                } else if (cmd !is EditorCommand.Undo && cmd !is EditorCommand.Redo && next.root != beforeRoot) {
                    val expectedCoalesced = isCoalescableCommand(cmd) &&
                        state.undoStack.isNotEmpty() &&
                        !state.hasSelection &&
                        next.selection.isCollapsed &&
                        state.lastUndoGroup != UndoGroupKind.NONE &&
                        next.lastUndoGroup == state.lastUndoGroup &&
                        state.lastUndoPath == next.selection.focus.path &&
                        state.lastUndoIndex == next.selection.focus.index - 1
                    val pushedNewUndo = next.undoStack.size > beforeUndoDepth ||
                        (beforeUndoDepth == EditorState.MAX_UNDO_DEPTH && next.undoStack.lastOrNull() != beforeUndoTop)
                    if (expectedCoalesced) {
                        assertEquals(beforeUndoDepth, next.undoStack.size, "Coalesced cmd=$cmd should not push extra undo")
                        assertEquals(beforeUndoTop, next.undoStack.lastOrNull())
                        val undone = MathEditorEngine.reduce(next, EditorCommand.Undo)
                        assertEquals(
                            beforeUndoTop?.root,
                            undone.root,
                            "Coalesced Undo failed to restore pre-run root at session=$sessionIdx step=$stepIdx cmd=$cmd",
                        )
                    } else {
                        assertTrue(
                            pushedNewUndo,
                            "Non-coalesced mutation cmd=$cmd failed to push undo at session=$sessionIdx step=$stepIdx",
                        )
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
