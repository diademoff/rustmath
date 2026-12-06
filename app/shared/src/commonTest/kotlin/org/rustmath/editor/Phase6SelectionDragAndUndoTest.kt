package org.rustmath.editor

import org.rustmath.editor.engine.EditorCommand
import org.rustmath.editor.engine.MoveRangeOps
import org.rustmath.editor.headless.HeadlessEditorSession
import org.rustmath.editor.model.Cursor
import org.rustmath.editor.model.NormalizedRange
import org.rustmath.editor.model.SlotPath
import org.rustmath.editor.model.TreeOps
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

/**
 * Phase 6 engine tests:
 * - Pure `EditorCommand.MoveRange` (same-row, cross-row, path remapping, WYSIWYG digit merge, forbidden drops, atomic undo).
 * - Always-balanced `EditorCommand.SetBalancedSelection` (paren/head boundary snapping & LCA lift).
 * - Smart Undo coalescing (digit runs & letter runs coalesce; structural ops, Backspace, MoveRange remain atomic).
 */
class Phase6SelectionDragAndUndoTest {
    @Test
    fun moveRangeHandlesCrossRowFractionAndRootMovesInSingleAtomicUndoStep() {
        // 1. `1 + x/2` -> `(1+x)/2` by moving `1+` (root[0..2]) into numerator index 0 (`Frac.num`, originally [2,0])!
        val s1 = HeadlessEditorSession().apply { runScript("1 + x / 2") }
        assertEquals("{1+frac({x},{2})}", s1.toProtocol())
        val from = NormalizedRange(SlotPath(), 0, 2) // `1+`
        val toNumStart = Cursor(SlotPath().child(2, 0), 0)
        assertTrue(MoveRangeOps.canDropAt(s1.state.root, from, toNumStart))

        val undoBefore = s1.state.undoStack.size
        s1.dispatch(EditorCommand.MoveRange(from, toNumStart))
        assertEquals("{frac({1+x},{2})}", s1.toProtocol())
        assertEquals(undoBefore + 1, s1.state.undoStack.size, "MoveRange must record strictly 1 atomic undo step")

        s1.runScript("undo")
        assertEquals("{1+frac({x},{2})}", s1.toProtocol())

        // 2. `√(x+1)` -> `√(x)+1` (move `+1` out of Root.radicand to root end).
        val s2 = HeadlessEditorSession().apply { runScript("sqrt x + 1") }
        assertEquals("{root2({x+1})}", s2.toProtocol())
        s2.dispatch(EditorCommand.MoveRange(NormalizedRange(SlotPath().child(0, 1), 1, 3), Cursor(SlotPath(), 1)))
        assertEquals("{root2({x})+1}", s2.toProtocol())

        // 3. `√(x)+1` -> `√(x+1)` (move `+1` back into Root.radicand end).
        s2.dispatch(EditorCommand.MoveRange(NormalizedRange(SlotPath(), 1, 3), Cursor(SlotPath().child(0, 1), 1)))
        assertEquals("{root2({x+1})}", s2.toProtocol())
    }

    @Test
    fun moveRangeSameRowRemapsIndexMergesDigitsWysiwygAndForbidsSelfOrDescendantDrop() {
        // Same-row forward move + adjacent-digit serialization: `2 + 3` -> `+32`; dropping `1` between `3` and `2` -> `312`.
        val s = HeadlessEditorSession().apply { runScript("2 + 3") }
        s.dispatch(EditorCommand.MoveRange(NormalizedRange(SlotPath(), 0, 1), Cursor(SlotPath(), 3)))
        assertEquals("{+32}", s.toProtocol())
        s.runScript("undo")
        assertEquals("{2+3}", s.toProtocol())

        val mid = HeadlessEditorSession().apply { runScript("1 + 3 2") }
        mid.dispatch(EditorCommand.MoveRange(NormalizedRange(SlotPath(), 0, 1), Cursor(SlotPath(), 3)))
        assertEquals("{+312}", mid.toProtocol())

        // Same-row backward move: `a + b` -> move `b` to index 0 -> `b|a+`.
        val b = HeadlessEditorSession().apply { runScript("a + b") }
        b.dispatch(EditorCommand.MoveRange(NormalizedRange(SlotPath(), 2, 3), Cursor(SlotPath(), 0)))
        assertEquals("b|a+", b.toDebugTree())

        // Forbidden drops: inside `from`, on `from` edges, inside descendant of `from`, and on forbidden `sin|(` index.
        val guard = HeadlessEditorSession().apply { runScript("sqrt x + 1 -> + sin y ->") }
        val rootRange = NormalizedRange(SlotPath(), 0, 1) // `Sqrt(x+1)`
        assertFalse(MoveRangeOps.canDropAt(guard.state.root, rootRange, Cursor(SlotPath(), 0)))
        assertFalse(MoveRangeOps.canDropAt(guard.state.root, rootRange, Cursor(SlotPath(), 1)))
        assertFalse(MoveRangeOps.canDropAt(guard.state.root, rootRange, Cursor(SlotPath().child(0, 1), 0)))
        // Index 3 is `sin|(` (forbidden caret index)!
        assertFalse(MoveRangeOps.canDropAt(guard.state.root, rootRange, Cursor(SlotPath(), 3)))

        val before = guard.state.root
        guard.dispatch(EditorCommand.MoveRange(rootRange, Cursor(SlotPath().child(0, 1), 1)))
        assertEquals(before, guard.state.root, "Forbidden drop must be a strict no-op")

        // Dropping a bare prefix head right before `(...)` must advance the collapsed cursor out of `sin|(`.
        val headRoot = org.rustmath.editor.model.RowNode(
            listOf(
                org.rustmath.editor.model.MathNode.Token(org.rustmath.editor.model.TokenKind.LPAREN, "("),
                org.rustmath.editor.model.MathNode.Token(org.rustmath.editor.model.TokenKind.VARIABLE, "x"),
                org.rustmath.editor.model.MathNode.Token(org.rustmath.editor.model.TokenKind.OPERATOR, "+"),
                org.rustmath.editor.model.MathNode.Token(org.rustmath.editor.model.TokenKind.DIGIT, "1"),
                org.rustmath.editor.model.MathNode.Token(org.rustmath.editor.model.TokenKind.RPAREN, ")"),
                org.rustmath.editor.model.MathNode.Token(org.rustmath.editor.model.TokenKind.OPERATOR, "+"),
                org.rustmath.editor.model.MathNode.FuncHead("sin"),
            ),
        )
        val headState = org.rustmath.editor.model.EditorState(
            root = headRoot,
            selection = org.rustmath.editor.model.Selection.collapsed(SlotPath(), headRoot.size),
        )
        val movedHead = org.rustmath.editor.engine.MathEditorEngine.reduce(
            headState,
            EditorCommand.MoveRange(NormalizedRange(SlotPath(), 6, 7), Cursor(SlotPath(), 0)),
        )
        assertEquals("{sin({x+1})+}", org.rustmath.editor.io.ProtocolSerializer.serialize(movedHead.root))
        val forbidden = org.rustmath.editor.analysis.RowAnalyzer.analyze(movedHead.root).forbiddenCaretIndices
        assertFalse(
            movedHead.cursor.index in forbidden,
            "Cursor after MoveRange must never park in a forbidden prefix-head dead zone",
        )
    }

    @Test
    fun setBalancedSelectionAlwaysSnapsToParenAndPrefixHeadBoundaries() {
        // Dragging from inside `sin(x+1)` across `)` expands cleanly to include `sin(...)` as a balanced group.
        val s = HeadlessEditorSession().apply { runScript("2 + sin x + 1 -> + 3") }
        // Root: [2(0), +(1), sin(2), ((3), x(4), +(5), 1(6), )(7), +(8), 3(9)]
        s.dispatch(EditorCommand.SetBalancedSelection(Cursor(SlotPath(), 5), Cursor(SlotPath(), 9)))
        val norm = TreeOps.normalizeSelection(s.state.root, s.state.selection)
        assertEquals(2, norm.start, "Must snap left boundary back to FuncHead('sin') at index 2")
        assertEquals(9, norm.end)

        // Cross-slot drag lifts cleanly via LCA to enclosing node and preserves backward drag direction.
        val f = HeadlessEditorSession().apply { runScript("a + b / c -> + d") }
        f.dispatch(EditorCommand.SetBalancedSelection(Cursor(SlotPath().child(2, 0), 0), Cursor(SlotPath(), 4)))
        val fNorm = TreeOps.normalizeSelection(f.state.root, f.state.selection)
        assertEquals(SlotPath(), fNorm.path)
        assertEquals(2, fNorm.start)
        assertEquals(4, fNorm.end)
        assertTrue(f.state.selection.anchor.index < f.state.selection.focus.index)

        f.dispatch(EditorCommand.SetBalancedSelection(Cursor(SlotPath().child(2, 0), 0), Cursor(SlotPath(), 0)))
        val backNorm = TreeOps.normalizeSelection(f.state.root, f.state.selection)
        assertEquals(0, backNorm.start)
        assertEquals(3, backNorm.end)
        assertTrue(
            f.state.selection.focus.index < f.state.selection.anchor.index,
            "Backward cross-slot drag must preserve reversed anchor/focus direction",
        )
    }

    @Test
    fun smartUndoCoalescesConsecutiveDigitsAndLettersWhileKeepingStructuralEditsAtomic() {
        // Consecutive digit run `1234` coalesces into 1 single undo step.
        val digits = HeadlessEditorSession().apply { runScript("1 2 3 4") }
        assertEquals("{1234}", digits.toProtocol())
        assertEquals(1, digits.state.undoStack.size, "Consecutive digits in same row must coalesce to 1 undo step")
        digits.runScript("undo")
        assertTrue(digits.state.isEmpty)

        // Consecutive letter run `abc` coalesces into 1 undo step, while `+` breaks coalescing.
        val mixed = HeadlessEditorSession().apply { runScript("a b c + 1 2 3") }
        assertEquals(3, mixed.state.undoStack.size, "Expected 3 undo groups: `abc`, `+`, `123`")
        mixed.runScript("undo")
        assertEquals("abc+|", mixed.toDebugTree())
        mixed.runScript("undo")
        assertEquals("abc|", mixed.toDebugTree())
        mixed.runScript("undo")
        assertTrue(mixed.state.isEmpty)

        // Navigating away and typing more digits starts a fresh undo group.
        val jumped = HeadlessEditorSession().apply { runScript("1 2 <- 9") }
        assertEquals(2, jumped.state.undoStack.size, "Cursor move breaks digit coalescing")
        jumped.runScript("undo")
        assertEquals("{12}", jumped.toProtocol())

        // Backspace edits are never coalesced into prior digit runs.
        val bs = HeadlessEditorSession().apply { runScript("1 2 3 bs bs") }
        assertEquals(3, bs.state.undoStack.size, "Each Backspace must remain an atomic undo step")

        // Undo followed by fresh typing must start a new undo snapshot (never merge into prior top).
        val afterUndo = HeadlessEditorSession().apply { runScript("1 + 2 3 undo 9") }
        assertEquals("{1+9}", afterUndo.toProtocol())
        assertEquals(3, afterUndo.state.undoStack.size, "Expected groups: `1`, `+`, `9` after undoing `23`")
        afterUndo.runScript("undo")
        assertEquals("1+|", afterUndo.toDebugTree())

        // Replacing an active selection with a digit forces a fresh atomic undo entry.
        val selReplace = HeadlessEditorSession().apply { runScript("1 2 sel_left 9") }
        assertEquals("{19}", selReplace.toProtocol())
        assertEquals(2, selReplace.state.undoStack.size, "Selection replacement must push a new undo snapshot")
        selReplace.runScript("undo")
        assertEquals("{12}", selReplace.toProtocol())

        // Hardware-typed digit runs and mixed hardware+touch digits coalesce into 1 undo step; Ctrl+Z undoes the whole run.
        val hwDigits = HeadlessEditorSession().apply { runScript("hw:12 3 hw:4") }
        assertEquals("{1234}", hwDigits.toProtocol())
        assertEquals(1, hwDigits.state.undoStack.size, "Contiguous hardware+touch digits coalesce into 1 undo step")
        hwDigits.runScript("undo")
        assertTrue(hwDigits.state.isEmpty)

        // Constants (`π`) do not coalesce into letter runs.
        val constSplit = HeadlessEditorSession().apply { runScript("a b pi c") }
        assertEquals(3, constSplit.state.undoStack.size, "Expected 3 groups: `ab`, `π`, `c`")
    }
}
