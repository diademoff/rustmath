package org.rustmath.editor

import org.rustmath.editor.engine.EditorCommand
import org.rustmath.editor.headless.HeadlessEditorSession
import org.rustmath.model.LocaleDto
import org.rustmath.ui.i18n.uiStringsFor
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class SmartParensAndSlurpTest {
    @Test
    fun rightParenPairsWithNearestEmptyParensAndAbsorbsInterveningNodes() {
        val s = HeadlessEditorSession()
        // Build 52*11+22, move cursor before 11, insert empty `()`, move cursor after 22, press `)`
        s.runScript("5 2 * 1 1 + 2 2 <- <- <- <- <- (")
        assertEquals("52·(|)11+22", s.toDebugTree())

        s.runScript("end )")
        assertEquals("52·(11+22)|", s.toDebugTree())
        assertEquals("{52*(11+22)}", s.toProtocol())

        // Undo restores state right before `)`
        s.runScript("undo")
        assertEquals("52·()11+22|", s.toDebugTree())
    }

    @Test
    fun rightParenPairingPreservesTrailingTermsAndRespectsRelationBoundary() {
        val s = HeadlessEditorSession()
        s.runScript("5 2 * 1 1 + 2 2 + 3 3 home -> -> -> ( -> -> -> -> -> -> )")
        assertEquals("52·(11+22)|+33", s.toDebugTree())
        assertEquals("{52*(11+22)+33}", s.toProtocol())

        // Inside outer parens, inner empty parens pairs before exiting outer parens
        val nested = HeadlessEditorSession()
        nested.runScript("( 5 2 * ( -> 1 1 + 2 2 )")
        assertEquals("(52·(11+22)|)", nested.toDebugTree())
        nested.runScript(")")
        assertEquals("(52·(11+22))|", nested.toDebugTree())

        // Never pairs across a relation `=` and never silently wraps trailing terms
        val eq = HeadlessEditorSession()
        eq.runScript("( -> 1 = 2 )")
        assertEquals("()1=2|", eq.toDebugTree())
    }

    @Test
    fun rightParenDoesNotSilentlyWrapTermWhenNoEmptyParensExists() {
        val s = HeadlessEditorSession()
        s.runScript("( x ) + 1 )")
        assertEquals("{(x)+1}", s.toProtocol())
    }

    @Test
    fun slurpRightPullsTermThenAdditiveOperatorAndTermIntoParens() {
        val s = HeadlessEditorSession()
        s.runScript("5 2 * 1 1 + 2 2 home -> -> -> (")
        assertEquals("52·(|)11+22", s.toDebugTree())
        assertTrue(s.capabilities().canSlurpRight)

        // 1st slurp pulls `11`
        s.runScript("slurp")
        assertEquals("52·(11|)+22", s.toDebugTree())
        assertTrue(s.capabilities().canSlurpRight)

        // 2nd slurp pulls `+22` atomically
        s.runScript("slurp")
        assertEquals("52·(11+22|)", s.toDebugTree())
        assertEquals("{52*(11+22)}", s.toProtocol())
        assertFalse(s.capabilities().canSlurpRight)
    }

    @Test
    fun slurpRightSupportsAllBinaryOperatorsAndStopsBeforeRelations() {
        val eq = HeadlessEditorSession()
        eq.runScript("( x ) + 1 = 5 home -> ->")
        assertEquals("(x|)+1=5", eq.toDebugTree())
        assertTrue(eq.capabilities().canSlurpRight)

        eq.runScript("slurp")
        assertEquals("(x+1|)=5", eq.toDebugTree())
        assertEquals("{(x+1)=5}", eq.toProtocol())
        assertFalse(eq.capabilities().canSlurpRight)

        // Calling slurp at `=` is a no-op
        eq.runScript("slurp")
        assertEquals("{(x+1)=5}", eq.toProtocol())

        // Works for subtraction, multiplication, and division as well
        val ops = HeadlessEditorSession()
        ops.runScript("( x ) - y * 2 div 3 home -> ->")
        ops.runScript("slurp")
        assertEquals("(x−y·2|)÷3", ops.toDebugTree())
        ops.runScript("slurp")
        assertEquals("(x−y·2÷3|)", ops.toDebugTree())
        assertEquals("{(x-y*2/3)}", ops.toProtocol())
    }

    @Test
    fun slurpRightDoesNotPullOperatorIntoEmptyParensOrDanglingOperator() {
        val empty = HeadlessEditorSession()
        empty.runScript("5 2 * 1 1 ( -> + 2 2 <- <- <- <-")
        assertEquals("52·11(|)+22", empty.toDebugTree())
        assertFalse(empty.capabilities().canSlurpRight)

        val dangling = HeadlessEditorSession()
        dangling.runScript("( x ) + <- <-")
        assertEquals("(x|)+", dangling.toDebugTree())
        assertFalse(dangling.capabilities().canSlurpRight)
    }

    @Test
    fun selectLeftAndSelectRightAdjustSelectionRangeForParensWrapping() {
        val s = HeadlessEditorSession()
        s.runScript("5 2 * 1 1 + 2 2 <- <- <- expand")
        assertEquals("52·[11]+22", s.toDebugTree())
        assertTrue(s.capabilities().hasSelection)

        // Extend selection rightward across `+22`
        s.dispatch(EditorCommand.SelectRight)
        s.dispatch(EditorCommand.SelectRight)
        s.dispatch(EditorCommand.SelectRight)
        assertEquals("52·[11+22]", s.toDebugTree())

        // Fine-tune back and forth with SelectLeft / SelectRight
        s.dispatch(EditorCommand.SelectLeft)
        assertEquals("52·[11+2]2", s.toDebugTree())
        s.dispatch(EditorCommand.SelectRight)
        assertEquals("52·[11+22]", s.toDebugTree())

        s.dispatch(EditorCommand.InsertParens)
        assertEquals("52·(11+22)|", s.toDebugTree())
        assertEquals("{52*(11+22)}", s.toProtocol())
    }

    @Test
    fun selectionChipStringsAreLocalizedInRuAndEn() {
        val ru = uiStringsFor(LocaleDto.RU)
        val en = uiStringsFor(LocaleDto.EN)
        assertTrue(ru.selectLeft.isNotBlank() && ru.selectRight.isNotBlank())
        assertTrue(en.selectLeft.isNotBlank() && en.selectRight.isNotBlank())
    }
}
