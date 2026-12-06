package org.rustmath.editor

import org.rustmath.editor.headless.HeadlessEditorSession
import org.rustmath.editor.headless.KeyboardTab
import org.rustmath.editor.headless.KeyAction
import org.rustmath.editor.headless.KeyId
import org.rustmath.editor.headless.MathKeyboardLayouts
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class AlgebraSystemsAndCalculusScenariosTest {
    @Test
    fun linearAndQuadraticEquations() {
        val s1 = HeadlessEditorSession()
        s1.runScript("2 x + 3 = 7")
        assertEquals("{2x+3=7}", s1.toProtocol())

        val s2 = HeadlessEditorSession()
        s2.runScript("x sq - 5 x + 6 = 0")
        assertEquals("{x^2-5x+6=0}", s2.toProtocol())

        val s3 = HeadlessEditorSession()
        s3.runScript("2 x sq + 3 x - 2 = 0")
        assertEquals("{2x^2+3x-2=0}", s3.toProtocol())
    }

    @Test
    fun inequalitiesAndAbsoluteValues() {
        val s1 = HeadlessEditorSession()
        s1.runScript("x sq - 5 x + 6 < 0")
        assertEquals("{x^2-5x+6<0}", s1.toProtocol())

        val s2 = HeadlessEditorSession()
        s2.runScript("abs 2 x - 1 -> <= 5")
        assertEquals("{abs({2x-1})<=5}", s2.toProtocol())

        val s3 = HeadlessEditorSession()
        s3.runScript("x sq > a")
        assertEquals("{x^2>a}", s3.toProtocol())
    }

    @Test
    fun logarithmsExponentialsAndNestedPowers() {
        val s1 = HeadlessEditorSession()
        s1.runScript("ln x + 1 -> = 2")
        assertEquals("{ln({x+1})=2}", s1.toProtocol())

        // Custom-base log: slot 0 is base (left), slot 1 is argument (right) matching reading order.
        val s2 = HeadlessEditorSession()
        s2.runScript("log 2 -> x -> = 3")
        assertEquals("{log({x},{2})=3}", s2.toProtocol())

        val s3 = HeadlessEditorSession()
        s3.runScript("2 ^ 3 ^ 2")
        assertEquals("{2^(3^2)}", s3.toProtocol())

        val s4 = HeadlessEditorSession()
        s4.runScript("e ^ x -> = 5")
        assertEquals("{\\e^x=5}", s4.toProtocol())
    }

    @Test
    fun system2x2AndUpgradeTo3x3AndDowngrade() {
        val s = HeadlessEditorSession()
        // Typing first equation then tapping sys2 moves it into row 0 automatically!
        s.runScript("x + y + z = 6 sys2 x - y = 0")
        assertTrue(s.capabilities().insideSystem)
        s.runScript("add_row y - z = 0")
        assertTrue(s.capabilities().canRemoveSystemRow)
        assertEquals(
            "{system({=({x+y+z},{6})},{=({x-y},{0})},{=({y-z},{0})})}",
            s.toProtocol(),
        )

        s.runScript("rm_row")
        assertEquals(
            "{system({=({x+y+z},{6})},{=({x-y},{0})})}",
            s.toProtocol(),
        )
    }

    @Test
    fun longPressVariantsCoverAllPrimaryKeys() {
        val s1 = HeadlessEditorSession()
        s1.runScript("lp:sqrt:0 x")
        assertEquals("{root({3},{x})}", s1.toProtocol())

        val s2 = HeadlessEditorSession()
        s2.runScript("lp:sqrt:1 4 -> x")
        assertEquals("{root({4},{x})}", s2.toProtocol())

        val s3 = HeadlessEditorSession()
        s3.runScript("x flick:sq")
        assertEquals("{x^3}", s3.toProtocol())

        val s4 = HeadlessEditorSession()
        s4.runScript("x flick:pow")
        assertEquals("{x^(-1)}", s4.toProtocol())

        val s5 = HeadlessEditorSession()
        s5.runScript("lp:x:0 lp:=:1 lp:pi:0")
        assertEquals("{y<=\\e}", s5.toProtocol())

        val s6 = HeadlessEditorSession()
        s6.runScript("1 2 3 clear")
        assertTrue(s6.state.isEmpty)

        val s7 = HeadlessEditorSession()
        s7.runScript("x flick:sq + x flick:pow")
        assertEquals("{x^3+x^(-1)}", s7.toProtocol())
    }

    @Test
    fun m3ReadyCalculusTemplatesSerializeCleanly() {
        val s1 = HeadlessEditorSession()
        s1.runScript("deriv x sq")
        assertEquals("{derivation_diff({x},{x^2})}", s1.toProtocol())

        val s2 = HeadlessEditorSession()
        s2.runScript("lim 0 -> sin x -> / x")
        assertEquals("{lim({x},{0},{frac({sin({x})},{x})})}", s2.toProtocol())

        val s3 = HeadlessEditorSession()
        s3.runScript("int x sq")
        assertEquals("{integral({x^2},{x})}", s3.toProtocol())

        val s4 = HeadlessEditorSession()
        s4.runScript("intdef 0 -> 1 -> x sq")
        assertEquals("{integral_def({0},{1},{x^2},{x})}", s4.toProtocol())
    }

    @Test
    fun keyboardTabsAndAllAbcLettersWorkDistinctly() {
        val s = HeadlessEditorSession()
        s.dispatch(KeyAction.SwitchTab(KeyboardTab.ABC))
        assertEquals(KeyboardTab.ABC, s.activeTab)

        val letters = MathKeyboardLayouts.abcGrid.flatten().filter { it.customCommand != null }
        assertTrue(letters.size >= 20)
        for (spec in letters) {
            val one = HeadlessEditorSession()
            one.dispatch(spec.primaryCommand())
            val expected = when (spec.label) {
                "e" -> "{\\e}"
                "i" -> "{\\i}"
                else -> "{${spec.label}}"
            }
            assertEquals(expected, one.toProtocol())
        }
    }

    @Test
    fun rightParenClosesOrCompletesWithGhostOpen() {
        val s1 = HeadlessEditorSession()
        s1.runScript("( x + 1 ) sq")
        assertEquals("{(x+1)^2}", s1.toProtocol())

        val s2 = HeadlessEditorSession()
        s2.runScript("2 + 3 )")
        assertEquals("{(2+3)}", s2.toProtocol())
    }

    @Test
    fun rationalEquationWithMultipleFractions() {
        val s = HeadlessEditorSession()
        s.runScript("1 / x + 1 -> + 1 / x - 1 -> = 2")
        assertEquals("{frac({1},{x+1})+frac({1},{x-1})=2}", s.toProtocol())
    }
}
