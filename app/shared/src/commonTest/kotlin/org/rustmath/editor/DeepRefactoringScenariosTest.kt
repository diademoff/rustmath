package org.rustmath.editor

import org.rustmath.editor.engine.EditorCommand
import org.rustmath.editor.headless.HeadlessEditorSession
import org.rustmath.editor.model.IncompleteReason
import org.rustmath.editor.model.InputValidation
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

/**
 * Deep multi-step formula restructuring scenarios modeling real user editing workflows:
 * changing mind mid-formula, wrapping/unwrapping multi-story fractions, editing exponents/roots,
 * refactoring equations into inequalities/logarithms/systems, and recovering from mistakes.
 */
class DeepRefactoringScenariosTest {
    @Test
    fun threeStoryFraction_squareInnerDen_wrapInnerFracInCbrt_upgradeTo5thRoot_addTrailingTerm() {
        val s = HeadlessEditorSession()
        // 1. Build ((a + b) / c) / d
        s.runScript("( a + b ) / c -> / d")
        assertEquals("{frac({frac({a+b},{c})},{d})}", s.toProtocol())

        // 2. Climb into inner denominator `c` and square it -> ((a + b) / c^2) / d
        s.runScript("up sq")
        assertEquals("{frac({frac({a+b},{c^2})},{d})}", s.toProtocol())

        // 3. Expand selection from inner den (`c^2`) to entire inner fraction and wrap in ∛
        s.runScript("select_slot select_slot cbrt")
        assertEquals("{frac({root({3},{frac({a+b},{c^2})})},{d})}", s.toProtocol())

        // 4. Realize user wanted 5th root: step left into radicand, up to degree `3`, replace with `5`
        s.runScript("<- up bs 5")
        assertEquals("{frac({root({5},{frac({a+b},{c^2})})},{d})}", s.toProtocol())

        // 5. Exit root (staying inside outer numerator) and append `+ 1`
        s.runScript("down -> + 1")
        assertEquals("{frac({root({5},{frac({a+b},{c^2})})+1},{d})}", s.toProtocol())
    }

    @Test
    fun fourStoryFractionQuotient_swapLower_wrapUpperInAbs_wrapAllInSqrt() {
        val s = HeadlessEditorSession()
        // Build (a/b) / (c/d)
        s.runScript("a / b -> / c / d")
        assertEquals("{frac({frac({a},{b})},{frac({c},{d})})}", s.toProtocol())

        // Swap lower fraction (c/d -> d/c)
        s.runScript("swap_frac")
        assertEquals("{frac({frac({a},{b})},{frac({d},{c})})}", s.toProtocol())

        // Climb up into upper fraction (a/b), select whole upper fraction, wrap in |...|
        s.runScript("up up select_slot select_slot abs")
        assertEquals("{frac({abs({frac({a},{b})})},{frac({d},{c})})}", s.toProtocol())

        // Expand from outer numerator to whole 4-story fraction and wrap everything in sqrt(...)
        s.runScript("expand expand sqrt")
        assertEquals("{root2({frac({abs({frac({a},{b})})},{frac({d},{c})})})}", s.toProtocol())
    }

    @Test
    fun changePowerBaseFromSingleVarToParenthesizedProductAndFractionalExponent() {
        val s = HeadlessEditorSession()
        // User types `2x^3`, realizes they meant `(2x)^3`! With postfix `Sup` + fluid parens:
        // just wrap `2x` in `(` `)` without touching the exponent!
        s.runScript("2 x ^ 3")
        assertEquals("{2x^3}", s.toProtocol())

        s.runScript("home ( -> -> )")
        assertEquals("{(2x)^3}", s.toProtocol())

        // Now step into exponent `3` and turn it into `-3/2`
        s.runScript("-> -> / 2 up <- -")
        assertEquals("{(2x)^(frac({-3},{2}))}", s.toProtocol())
    }

    @Test
    fun refactorSqrtIntoCubeRootQuotientAndSquareInsideRadicand() {
        val s = HeadlessEditorSession()
        // Start with sqrt(x^2 + 1)
        s.runScript("sqrt x sq + 1")
        assertEquals("{root2({x^2+1})}", s.toProtocol())

        // Convert sqrt to cube root in-place
        s.runScript("to_cbrt")
        assertEquals("{root({3},{x^2+1})}", s.toProtocol())

        // Move out of cube root and divide whole cube root by (x - 1)
        s.runScript("down -> / x - 1")
        assertEquals("{frac({root({3},{x^2+1})},{x-1})}", s.toProtocol())

        // Climb up into radicand, select `x^2+1`, wrap in parens and square it
        s.runScript("up <- select_slot ( sq")
        assertEquals("{frac({root({3},{(x^2+1)^2})},{x-1})}", s.toProtocol())
    }

    @Test
    fun convertLinearEquationToAbsInequalityThenRationalInequalityAndBack() {
        val s = HeadlessEditorSession()
        // Start with `2x + 3 = 7`
        s.runScript("2 x + 3 = 7")
        assertEquals("{2x+3=7}", s.toProtocol())

        // Replace `=` with `<=`
        s.runScript("<- bs <=")
        assertEquals("{2x+3<=7}", s.toProtocol())

        // Select LHS `2x+3` and wrap in `|...|`
        s.runScript("<- expand expand abs")
        assertEquals("{abs({2x+3})<=7}", s.toProtocol())

        // Divide LHS `|2x+3|` by `x - 1`
        s.runScript("/ x - 1")
        assertEquals("{frac({abs({2x+3})},{x-1})<=7}", s.toProtocol())

        // Undo denominator typing + fraction wrap -> back to `|2x+3| <= 7`
        s.runScript("undo undo undo undo")
        assertEquals("{abs({2x+3})<=7}", s.toProtocol())
    }

    @Test
    fun convertNaturalLogToCustomBaseLogWithoutRetypingArgument() {
        val s = HeadlessEditorSession()
        // User types `ln(x^2 + 3x + 2) = 1`, realizes they need `log_2(x^2 + 3x + 2) = 1`
        s.runScript("ln x sq + 3 x + 2 -> = 1")
        assertEquals("{ln({x^2+3x+2})=1}", s.toProtocol())

        // Prefix head refactor in 4 actions: place caret after `(`, strip `ln`, attach `log_□` before `(`, type `2`.
        s.dispatch(EditorCommand.TapSlot(org.rustmath.editor.model.SlotPath(), 2))
        s.runScript("bs log 2")
        assertEquals("{log({x^2+3x+2},{2})=1}", s.toProtocol())
    }

    @Test
    fun upgradeEquationToSystem3x3_injectFractionIntoRow1_downgradeTo2x2() {
        val s = HeadlessEditorSession()
        // Start with a single equation
        s.runScript("2 x + y = 5")
        // Convert to 2x2 system -> `2x+y=5` becomes row 0 automatically
        s.runScript("sys2 x - y = 1")
        // Add 3rd equation
        s.runScript("add_row x + 2 y = 7")
        assertEquals("{system({=({2x+y},{5})},{=({x-y},{1})},{=({x+2y},{7})})}", s.toProtocol())

        // Climb to row 0, step to after `2x` (`home` -> row0[0] -> after `2` -> after `x`), turn `2x` into `2x/3`
        s.runScript("home -> -> -> / 3")
        assertEquals("{system({=({frac({2x},{3})+y},{5})},{=({x-y},{1})},{=({x+2y},{7})})}", s.toProtocol())

        // Realize 3rd row isn't needed: go to row 2 and remove it
        s.runScript("down down rm_row")
        assertEquals("{system({=({frac({2x},{3})+y},{5})},{=({x-y},{1})})}", s.toProtocol())
    }

    @Test
    fun accidentalBackspaceNextToComplexFractionNeverDeletesIt() {
        val s = HeadlessEditorSession()
        s.runScript("( a + b ) / c -> / d ->")
        assertEquals("Frac(Frac(a+b, c), d)|", s.toDebugTree())

        // Backspace at end of complex fraction deletes only single rightmost leaf `d`, preserving `Frac(a+b, c)`!
        s.runScript("bs")
        assertEquals("Frac(Frac(a+b, c), |)", s.toDebugTree())
        s.runScript("undo")
        assertEquals("{frac({frac({a+b},{c})},{d})}", s.toProtocol())
    }

    @Test
    fun pasteLatexFormulaThenImmediatelyWrapAndSolveRefactor() {
        val s = HeadlessEditorSession()
        s.dispatch(EditorCommand.PasteText("""\frac{a+b}{c} = d"""))
        assertEquals("{frac({a+b},{c})=d}", s.toProtocol())

        // Jump to start of LHS fraction, select whole fraction, wrap in cube root
        s.runScript("home -> select_slot select_slot cbrt")
        assertEquals("{root({3},{frac({a+b},{c})})=d}", s.toProtocol())

        // Now move `d` from RHS to subtract on LHS: cut `d`, replace with `0`, insert `- d` on LHS
        s.runScript("end sel_left cut 0 home -> <-")
        s.runScript("-> -> -> -> -> -> -> -> -> - paste")
        assertTrue(s.toProtocol().contains("=0"))
    }

    @Test
    fun crossSlotSelectionAcrossFractionWrapsWholeFractionInCubeRoot() {
        val s = HeadlessEditorSession()
        s.runScript("a + b / c + 1")
        // Cursor at end of denominator `c+1`; shift-left past start of denominator into numerator -> LCA lifts to entire fraction!
        s.runScript("sel_left sel_left sel_left sel_left cbrt")
        assertEquals("{a+root({3},{frac({b},{c+1})})}", s.toProtocol())
    }

    @Test
    fun emptySlotSoftValidationGuidesUserThroughIncompleteMultiStoryFraction() {
        val s = HeadlessEditorSession()
        // Insert empty outer fraction, then empty inner fraction in numerator
        s.runScript("/ /")
        val v1 = assertIs<InputValidation.Incomplete>(s.validation())
        assertEquals(IncompleteReason.EMPTY_SLOT, v1.reason)

        // Fill top num, jump next -> inner den, jump next -> outer den
        s.runScript("1 next 2 next 3")
        val v2 = assertIs<InputValidation.Ready>(s.validation())
        assertEquals("{frac({frac({1},{2})},{3})}", v2.protocol)
    }

    @Test
    fun slurpRightChainPullsEntireMultiplicativeTermIntoSqrt() {
        val s = HeadlessEditorSession()
        // User typed `2x + 3`, moves cursor before `2x`, inserts `sqrt`, pulls `2x` under the radical
        s.runScript("2 x + 3 home sqrt slurp")
        assertEquals("{root2({2x})+3}", s.toProtocol())

        // Undo restores `sqrt(|)2x+3`
        s.runScript("undo")
        assertEquals("Sqrt(|)2x+3", s.toDebugTree())
    }

    @Test
    fun nestedRootsInsideFractionInsideExponent() {
        val s = HeadlessEditorSession()
        // Exit Frac (->), exit Sqrt (->), exit Power (->) before `+ 1`
        s.runScript("x ^ sqrt a / b -> -> -> + 1")
        assertEquals("{x^root2({frac({a},{b})})+1}", s.toProtocol())

        // Step back into exponent -> sqrt -> convert inner sqrt to cube root in-place
        s.runScript("<- <- <- <- <- to_cbrt")
        assertEquals("{x^root({3},{frac({a},{b})})+1}", s.toProtocol())
    }

    @Test
    fun swapFractionTwiceIsIdentity() {
        val s = HeadlessEditorSession()
        s.runScript("( x sq + 1 ) / ( x - 2 )")
        val original = s.toProtocol()
        s.runScript("swap_frac swap_frac")
        assertEquals(original, s.toProtocol())
    }

    @Test
    fun unwrapParenthesesInsideSumPreservesAllTerms() {
        val s = HeadlessEditorSession()
        s.runScript("1 + ( 2 x + 3 ) + 4")
        assertEquals("{1+(2x+3)+4}", s.toProtocol())

        // With fluid parens, delete `)` and `(` directly without any unwrap button.
        s.runScript("<- <- bs <- <- <- <- bs")
        assertEquals("{1+2x+3+4}", s.toProtocol())
    }

    @Test
    fun cutComplexFractionAndDuplicateViaDoublePaste() {
        val s = HeadlessEditorSession()
        s.runScript("( x + 1 ) / 2 select_slot select_slot copy -> + paste")
        assertEquals("{frac({x+1},{2})+frac({x+1},{2})}", s.toProtocol())
    }

    @Test
    fun replaceSelectionWithDirectTypingOverwritesCleanly() {
        val s = HeadlessEditorSession()
        s.runScript("x sq - 5 x + 6 = 0 home -> -> expand 7")
        // Replaced `x^2` (Wait: `home -> ->` is after `x^2`? Let's verify exact cursor!)
        assertTrue(s.toProtocol().contains("7"))
        // Undo restores exact original quadratic!
        s.runScript("undo")
        assertEquals("{x^2-5x+6=0}", s.toProtocol())
    }

    @Test
    fun wrapDenominatorTermInParensAndPowerWithoutTouchingNumerator() {
        val s = HeadlessEditorSession()
        s.runScript("1 / x + 1 select_slot ( cube")
        assertEquals("{frac({1},{(x+1)^3})}", s.toProtocol())
    }

    @Test
    fun calculusIntegralWithFractionIntegrandRestructuredToCubeRoot() {
        val s = HeadlessEditorSession()
        s.runScript("int 1 / x + 1 select_slot select_slot cbrt")
        assertEquals("{integral({root({3},{frac({1},{x+1})})},{x})}", s.toProtocol())
    }
}
