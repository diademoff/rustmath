package org.rustmath.editor

import org.rustmath.editor.engine.EditorCommand
import org.rustmath.editor.headless.HeadlessEditorSession
import org.rustmath.editor.model.SlotPath
import org.rustmath.editor.model.TreeOps
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class NavigationAndSelectionTest {
    @Test
    fun leftAndRightDfsTraverseFractionCompletely() {
        val s = HeadlessEditorSession()
        s.runScript("1 / 2")
        assertEquals("Frac(1, 2|)", s.toDebugTree())

        s.runScript("<-")
        assertEquals("Frac(1, |2)", s.toDebugTree())
        s.runScript("<-")
        assertEquals("Frac(1|, 2)", s.toDebugTree())
        s.runScript("<-")
        assertEquals("Frac(|1, 2)", s.toDebugTree())
        s.runScript("<-")
        assertEquals("|Frac(1, 2)", s.toDebugTree())

        // Forward traversal back to end
        s.runScript("-> -> -> -> ->")
        assertEquals("Frac(1, 2)|", s.toDebugTree())
    }

    @Test
    fun leftAndRightTraverseNthRootDegreeAndRadicand() {
        val s = HeadlessEditorSession()
        s.runScript("nroot 3 -> x")
        assertEquals("Root(3, x|)", s.toDebugTree())
        s.runScript("<- <-")
        assertEquals("Root(3|, x)", s.toDebugTree())
        s.runScript("<- <-")
        assertEquals("|Root(3, x)", s.toDebugTree())
        s.runScript("-> -> -> -> ->")
        assertEquals("Root(3, x)|", s.toDebugTree())
    }

    @Test
    fun upAndDownBetweenPowerBaseAndExponent() {
        val s = HeadlessEditorSession()
        s.runScript("x ^ 2 + 1")
        assertEquals("Pow(x, 2+1|)", s.toDebugTree())
        s.runScript("down")
        assertEquals("Pow(x|, 2+1)", s.toDebugTree())
        s.runScript("up")
        assertEquals("Pow(x, 2+1|)", s.toDebugTree())
    }

    @Test
    fun upAndDownBetweenNthRootDegreeAndRadicand() {
        val s = HeadlessEditorSession()
        s.runScript("cbrt x + 1")
        assertEquals("Root(3, x+1|)", s.toDebugTree())
        s.runScript("up")
        assertEquals("Root(3|, x+1)", s.toDebugTree())
        s.runScript("down")
        assertEquals("Root(3, x+1|)", s.toDebugTree())
    }

    @Test
    fun upAndDownAcrossSystemRows() {
        val s = HeadlessEditorSession()
        s.runScript("sys3 x + y = 3 down x - y = 1 down y + z = 2")
        assertEquals("Sys(x+y=3; x−y=1; y+z=2|)", s.toDebugTree())
        s.runScript("up")
        assertEquals("Sys(x+y=3; x−y=1|; y+z=2)", s.toDebugTree())
        s.runScript("up")
        assertEquals("Sys(x+y=3|; x−y=1; y+z=2)", s.toDebugTree())
        s.runScript("down down")
        assertEquals("Sys(x+y=3; x−y=1; y+z=2|)", s.toDebugTree())
    }

    @Test
    fun expandSelectionClimbsSemanticLevels() {
        val s = HeadlessEditorSession()
        s.runScript("12 x + 3 = 7 home -> ->")
        assertEquals("12|x+3=7", s.toDebugTree())

        // 1: contiguous number `12`
        s.runScript("expand")
        assertEquals("[12]x+3=7", s.toDebugTree())

        // 2: multiplicative term `12x`
        s.runScript("expand")
        assertEquals("[12x]+3=7", s.toDebugTree())

        // 3: equation side `12x+3`
        s.runScript("expand")
        assertEquals("[12x+3]=7", s.toDebugTree())

        // 4: full equation `12x+3=7`
        s.runScript("expand")
        assertEquals("[12x+3=7]", s.toDebugTree())
    }

    @Test
    fun shrinkSelectionDescendsIntoStructuralPrimarySlot() {
        val s = HeadlessEditorSession()
        s.runScript("sqrt x + 1 -> sel_left")
        assertEquals("[Sqrt(x+1)]", s.toDebugTree())
        s.runScript("shrink")
        assertEquals("Sqrt([x+1])", s.toDebugTree())
        s.runScript("shrink")
        assertEquals("Sqrt(x+1|)", s.toDebugTree())
    }

    @Test
    fun crossSlotSelectionNormalizesToLowestCommonAncestor() {
        val s = HeadlessEditorSession()
        s.runScript("1 / 2")
        // Cursor at end of denominator (2|); select left repeatedly into numerator!
        s.runScript("sel_left sel_left")
        val normalized = TreeOps.normalizeSelection(s.state.root, s.state.selection)
        assertEquals(SlotPath(), normalized.path)
        assertEquals(0, normalized.start)
        assertEquals(1, normalized.end)
        assertEquals("[Frac(1, 2)]", s.toDebugTree())
    }

    @Test
    fun moveLeftAndRightCollapseSelectionToEdges() {
        val s = HeadlessEditorSession()
        s.runScript("a + b + c home -> -> sel_right sel_right sel_right")
        assertEquals("a+[b+c]", s.toDebugTree())

        s.runScript("<-")
        assertEquals("a+|b+c", s.toDebugTree())
        assertFalse(s.state.hasSelection)

        s.runScript("sel_right sel_right sel_right ->")
        assertEquals("a+b+c|", s.toDebugTree())
        assertFalse(s.state.hasSelection)
    }

    @Test
    fun jumpNextSlotVisitsEveryEmptyPlaceholderInOrder() {
        val s = HeadlessEditorSession()
        s.runScript("/ -> -> + /")
        // Two empty fractions: Frac(□, □) + Frac(□, □)
        assertEquals("Frac(, )+Frac(|, )", s.toDebugTree())

        s.runScript("next")
        assertEquals("Frac(, )+Frac(, |)", s.toDebugTree())

        // Wraps around to first empty slot!
        s.runScript("next")
        assertEquals("Frac(|, )+Frac(, )", s.toDebugTree())

        s.runScript("1 next 2 next 3 next 4")
        assertEquals("{frac({1},{2})+frac({3},{4})}", s.toProtocol())
    }

    @Test
    fun tapTreePlacesCursorAccuratelyAndClampsOutOfBounds() {
        val s = HeadlessEditorSession()
        s.runScript("( a + b ) / c -> / d")
        val topNumPath = SlotPath().child(0, 0).child(0, 0)
        s.dispatch(EditorCommand.TapSlot(topNumPath, 1))
        assertEquals("Frac(Frac(a|+b, c), d)", s.toDebugTree())

        // Out-of-bounds index clamps safely
        s.dispatch(EditorCommand.TapSlot(topNumPath, 999))
        assertEquals("Frac(Frac(a+b|, c), d)", s.toDebugTree())

        // Non-existent path falls back safely without crashing
        s.dispatch(EditorCommand.TapSlot(SlotPath().child(99, 5), 10))
        assertTrue(TreeOps.rowAt(s.state.root, s.state.cursor.path) != null)
    }

    @Test
    fun navigationDoesNotPolluteUndoHistory() {
        val s = HeadlessEditorSession()
        s.runScript("x + 1")
        val undoDepth = s.state.undoStack.size
        s.runScript("<- <- -> home end expand shrink clear_sel")
        assertEquals(undoDepth, s.state.undoStack.size)
    }
}
