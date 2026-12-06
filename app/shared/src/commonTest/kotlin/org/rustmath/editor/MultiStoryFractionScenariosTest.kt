package org.rustmath.editor

import org.rustmath.editor.headless.HeadlessEditorSession
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class MultiStoryFractionScenariosTest {
    @Test
    fun buildThreeStoryFractionNaturally() {
        val s = HeadlessEditorSession()
        s.runScript("( a + b ) / c -> / d")
        assertEquals("{frac({frac({a+b},{c})},{d})}", s.toProtocol())
    }

    @Test
    fun threeStoryFraction_wrapNumeratorInCubeRoot_viaExpandSelection() {
        val s = HeadlessEditorSession()
        s.runScript("( a + b ) / c -> / d")
        assertEquals("{frac({frac({a+b},{c})},{d})}", s.toProtocol())

        // Climb up into inner denominator `c`, expand `c` -> `frac(a+b, c)`, wrap with ∛
        s.runScript("up expand expand cbrt")
        assertEquals("{frac({root({3},{frac({a+b},{c})})},{d})}", s.toProtocol())
    }

    @Test
    fun threeStoryFraction_wrapNumeratorInCubeRoot_viaLongPressSqrt() {
        val s = HeadlessEditorSession()
        s.runScript("( a + b ) / c -> / d")
        s.runScript("up select_slot select_slot lp:sqrt:0")
        assertEquals("{frac({root({3},{frac({a+b},{c})})},{d})}", s.toProtocol())
    }

    @Test
    fun threeStoryFraction_wrapNumeratorInCubeRoot_viaSlurpRight() {
        val s = HeadlessEditorSession()
        s.runScript("( a + b ) / c -> / d")
        // Navigate to index 0 of outer numerator (right before inner fraction)
        s.runScript("home ->")
        assertEquals("Frac(|Frac(a+b, c), d)", s.toDebugTree())
        // Insert empty cube root, then slurp the inner fraction right into radicand
        s.runScript("cbrt")
        assertTrue(s.capabilities().canSlurpRight)
        s.runScript("slurp")
        assertEquals("{frac({root({3},{frac({a+b},{c})})},{d})}", s.toProtocol())
    }

    @Test
    fun threeStoryFraction_wrapNumeratorInCubeRoot_viaDeleteForwardSlurp() {
        val s = HeadlessEditorSession()
        s.runScript("( a + b ) / c -> / d home -> cbrt del")
        assertEquals("{frac({root({3},{frac({a+b},{c})})},{d})}", s.toProtocol())
    }

    @Test
    fun threeStoryFraction_wrapNumeratorInSqrt_thenConvertToCubeRootInPlace() {
        val s = HeadlessEditorSession()
        s.runScript("( a + b ) / c -> / d up select_slot select_slot sqrt")
        assertEquals("{frac({root2({frac({a+b},{c})})},{d})}", s.toProtocol())

        // Step inside sqrt and convert in-place to cube root (degree pre-selected so user can override!)
        s.runScript("<-")
        assertTrue(s.capabilities().canConvertSqrtToNthRoot)
        s.runScript("to_cbrt")
        assertEquals("{frac({root({3},{frac({a+b},{c})})},{d})}", s.toProtocol())

        // User can even change 3 -> 5 immediately because degree is selected!
        s.runScript("5")
        assertEquals("{frac({root({5},{frac({a+b},{c})})},{d})}", s.toProtocol())

        // And convert back to plain sqrt in-place
        assertTrue(s.capabilities().canConvertNthRootToSqrt)
        s.runScript("to_sqrt")
        assertEquals("{frac({root2({frac({a+b},{c})})},{d})}", s.toProtocol())
    }

    @Test
    fun threeStoryFraction_wrapNumeratorInCubeRoot_viaCutAndPaste() {
        val s = HeadlessEditorSession()
        s.runScript("( a + b ) / c -> / d up select_slot select_slot cut")
        assertTrue(s.capabilities().canPaste)
        s.runScript("cbrt paste")
        assertEquals("{frac({root({3},{frac({a+b},{c})})},{d})}", s.toProtocol())
    }

    @Test
    fun threeStoryFraction_wrapNumeratorInNthRoot_customIndex4() {
        val s = HeadlessEditorSession()
        s.runScript("( a + b ) / c -> / d up select_slot select_slot nroot 4")
        assertEquals("{frac({root({4},{frac({a+b},{c})})},{d})}", s.toProtocol())
    }

    @Test
    fun threeStoryFraction_wrapDenominatorInSqrtAndSquare() {
        val s = HeadlessEditorSession()
        s.runScript("( a + b ) / c -> / d + 1")
        // Select whole outer denominator `d+1` and wrap in sqrt, then square it
        s.runScript("select_slot sqrt")
        assertEquals("{frac({frac({a+b},{c})},{root2({d+1})})}", s.toProtocol())
        s.runScript("sq")
        assertEquals("{frac({frac({a+b},{c})},{(root2({d+1}))^2})}", s.toProtocol())
    }

    @Test
    fun threeStoryFraction_swapOuterAndInnerNumeratorDenominator() {
        val s = HeadlessEditorSession()
        s.runScript("( a + b ) / c -> / d")
        // Cursor is in outer denominator `d` -> swap outer fraction
        assertTrue(s.capabilities().canSwapFraction)
        s.runScript("swap_frac")
        assertEquals("{frac({d},{frac({a+b},{c})})}", s.toProtocol())

        // Jump down into inner fraction and swap inner num/den
        s.runScript("down swap_frac")
        assertEquals("{frac({d},{frac({c},{a+b})})}", s.toProtocol())
    }

    @Test
    fun threeStoryFraction_unwrapCubeRootPreservesInnerFraction() {
        val s = HeadlessEditorSession()
        s.runScript("( a + b ) / c -> / d up select_slot select_slot cbrt")
        assertEquals("{frac({root({3},{frac({a+b},{c})})},{d})}", s.toProtocol())

        // Enter cube root and unwrap -> returns to original 3-story fraction
        s.runScript("<- unwrap")
        assertEquals("{frac({frac({a+b},{c})},{d})}", s.toProtocol())
    }

    @Test
    fun threeStoryFraction_undoAndRedoFullRestructuring() {
        val s = HeadlessEditorSession()
        s.runScript("( a + b ) / c -> / d")
        val beforeWrap = s.toProtocol()
        s.runScript("up expand expand cbrt")
        val afterWrap = s.toProtocol()
        assertEquals("{frac({root({3},{frac({a+b},{c})})},{d})}", afterWrap)

        s.runScript("undo")
        assertEquals(beforeWrap, s.toProtocol())
        assertTrue(s.state.canRedo)

        s.runScript("redo")
        assertEquals(afterWrap, s.toProtocol())
    }

    @Test
    fun fourStoryFraction_elevatorNavigationUpAndDown() {
        val s = HeadlessEditorSession()
        // Build (((a / b) / c) / d)
        s.runScript("a / b -> / c -> / d")
        assertEquals("{frac({frac({frac({a},{b})},{c})},{d})}", s.toProtocol())
        assertEquals("Frac(Frac(Frac(a, b), c), d|)", s.toDebugTree())

        s.runScript("up")
        assertEquals("Frac(Frac(Frac(a, b), c|), d)", s.toDebugTree())
        s.runScript("up")
        assertEquals("Frac(Frac(Frac(a, b|), c), d)", s.toDebugTree())
        s.runScript("up")
        assertEquals("Frac(Frac(Frac(a|, b), c), d)", s.toDebugTree())

        // Climb all the way back down
        s.runScript("down")
        assertEquals("Frac(Frac(Frac(a, b|), c), d)", s.toDebugTree())
        s.runScript("down")
        assertEquals("Frac(Frac(Frac(a, b), c|), d)", s.toDebugTree())
        s.runScript("down")
        assertEquals("Frac(Frac(Frac(a, b), c), d|)", s.toDebugTree())
    }

    @Test
    fun copyTwoStoryFractionIntoExponent() {
        val s = HeadlessEditorSession()
        s.runScript("a / b -> + x ^")
        // Go back to fraction, select it, copy, jump to empty exponent, paste
        s.runScript("home -> select_slot select_slot copy next paste")
        assertEquals("{frac({a},{b})+x^(frac({a},{b}))}", s.toProtocol())
    }

    @Test
    fun wrapWholeFractionInAbsAndParens() {
        val s = HeadlessEditorSession()
        s.runScript("x + 1 / x - 1 select_slot select_slot abs")
        assertEquals("{x+abs({frac({1},{x-1})})}", s.toProtocol())
    }

    @Test
    fun wrapAdditionIntoFractionNumeratorViaSelection() {
        val s = HeadlessEditorSession()
        s.runScript("2 x + 3 = 7 home -> -> -> expand expand / 5")
        assertEquals("{frac({2x+3},{5})=7}", s.toProtocol())
    }

    @Test
    fun fractionInNumeratorPlusTermThenWrapWholeOuterNumerator() {
        val s = HeadlessEditorSession()
        // (a/b + 1) / c, then wrap entire outer numerator (a/b + 1) under cube root
        s.runScript("( a / b -> + 1 ) / c")
        assertEquals("{frac({frac({a},{b})+1},{c})}", s.toProtocol())

        s.runScript("up select_slot cbrt")
        assertEquals("{frac({root({3},{frac({a},{b})+1})},{c})}", s.toProtocol())
    }

    @Test
    fun editInsideWrappedCubeRootNumeratorWithoutUnwrapping() {
        val s = HeadlessEditorSession()
        s.runScript("( a + b ) / c -> / d up select_slot select_slot cbrt")
        // Step back into cube root -> inner frac -> den (`c`), add `+1` to `c`
        s.runScript("<- <- + 1")
        assertEquals("{frac({root({3},{frac({a+b},{c+1})})},{d})}", s.toProtocol())
    }

    @Test
    fun refactorQuadraticEquationIntoRationalEquationAndLogEquation() {
        val s = HeadlessEditorSession()
        // Flat postfix `x^2-5x+6=0`: `home ->` puts cursor after `x`, 1st expand selects `x^2`, 2nd expand selects LHS `x^2-5x+6`!
        s.runScript("x sq - 5 x + 6 = 0 home -> expand expand / x - 2")
        assertEquals("{frac({x^2-5x+6},{x-2})=0}", s.toProtocol())

        // Undo denominator (`2`, `-`, `x`) + fraction wrap -> back to selected LHS `x^2-5x+6`, wrap in ln(...)
        s.runScript("undo undo undo undo ln")
        assertEquals("{ln({x^2-5x+6})=0}", s.toProtocol())
    }

    @Test
    fun combineTwoFractionsIntoFourStoryQuotientViaCutPaste() {
        val s = HeadlessEditorSession()
        // User typed a/b + c/d, realizes they wanted (a/b) / (c/d)
        s.runScript("a / b -> + c / d")
        assertEquals("{frac({a},{b})+frac({c},{d})}", s.toProtocol())

        // Select second fraction c/d, cut it, delete '+', wrap a/b into fraction and paste c/d in denominator!
        s.runScript("select_slot select_slot cut bs / paste")
        assertEquals("{frac({frac({a},{b})},{frac({c},{d})})}", s.toProtocol())
    }

    @Test
    fun wrapViaDirectCommandWhenCollapsedSelectsSlotAutomatically() {
        val s = HeadlessEditorSession()
        s.runScript("a + b / c")
        // Cursor in denominator `c` (collapsed) -> wrap_cbrt wraps slot `c`
        s.runScript("wrap_cbrt")
        assertEquals("{a+frac({b},{root({3},{c})})}", s.toProtocol())
    }
}
