package org.rustmath.editor

import org.rustmath.editor.analysis.RowAnalyzer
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
    fun fluidOpenParenImmediatelyCompletesWithGhostCloseInTwoActions() {
        val s = HeadlessEditorSession()
        // Build `52·11+22`, place cursor before `11`, press `(` -> ghost `)` closes at segment end!
        s.runScript("5 2 * 1 1 + 2 2 <- <- <- <- <- (")
        assertEquals("52·(|11+22", s.toDebugTree())
        assertEquals("{52*(11+22)}", s.toProtocol())

        val analysis = RowAnalyzer.analyze(s.state.root)
        assertEquals(setOf(3), analysis.unclosedOpens)
        assertEquals(1, analysis.ghostClosesAt[s.state.root.size]?.size)

        // Closing explicitly at end turns ghost `)` into real `)` with identical protocol.
        s.runScript("end )")
        assertEquals("52·(11+22)|", s.toDebugTree())
        assertEquals("{52*(11+22)}", s.toProtocol())
        assertTrue(RowAnalyzer.analyze(s.state.root).unclosedOpens.isEmpty())
    }

    @Test
    fun deletingCloseParenExtendsGroupWithGhostCloseInTwoActions() {
        val s = HeadlessEditorSession()
        s.runScript("( 1 1 + 2 2 ) + 3 3")
        assertEquals("{(11+22)+33}", s.toProtocol())

        // Move right after `)` and press `bs` -> single symmetric paren delete, ghost `)` moves to end!
        s.runScript("<- <- <- bs")
        assertEquals("(11+22|+33", s.toDebugTree())
        assertEquals("{(11+22+33)}", s.toProtocol())
    }

    @Test
    fun fluidParensNeverCrossRelationOrCommaBoundary() {
        val s = HeadlessEditorSession()
        s.runScript("( x + 1 = 2")
        assertEquals("{(x+1)=2}", s.toProtocol())
        val analysis = RowAnalyzer.analyze(s.state.root)
        assertEquals(1, analysis.ghostClosesAt[4]?.size)
    }

    @Test
    fun emptyParenPairDeletesAtomicallyFromEitherSide() {
        val inside = HeadlessEditorSession()
        inside.runScript("2 + ( ) <- bs")
        assertEquals("2+|", inside.toDebugTree())

        val after = HeadlessEditorSession()
        after.runScript("2 + ( ) bs")
        assertEquals("2+|", after.toDebugTree())

        val before = HeadlessEditorSession()
        before.runScript("2 + ( ) <- <- del")
        assertEquals("2+|", before.toDebugTree())
    }

    @Test
    fun rightParenClimbsOutOfExponentToCloseAncestorOpenParen() {
        val s = HeadlessEditorSession()
        s.runScript("( x ^ 2 )")
        assertEquals("{(x^2)}", s.toProtocol())
        assertEquals("(xSup(2))|", s.toDebugTree())
    }

    @Test
    fun selectLeftAndSelectRightAdjustSelectionRangeForParensWrapping() {
        val s = HeadlessEditorSession()
        s.runScript("5 2 * 1 1 + 2 2 <- <- <- expand")
        assertEquals("52·[11]+22", s.toDebugTree())
        assertTrue(s.capabilities().hasSelection)

        s.dispatch(EditorCommand.SelectRight)
        s.dispatch(EditorCommand.SelectRight)
        s.dispatch(EditorCommand.SelectRight)
        assertEquals("52·[11+22]", s.toDebugTree())

        s.dispatch(EditorCommand.SelectLeft)
        assertEquals("52·[11+2]2", s.toDebugTree())
        s.dispatch(EditorCommand.SelectRight)
        assertEquals("52·[11+22]", s.toDebugTree())

        s.dispatch(EditorCommand.InsertParens)
        assertEquals("52·(11+22)|", s.toDebugTree())
        assertEquals("{52*(11+22)}", s.toProtocol())
    }

    @Test
    fun rightParenOnEmptyRowIsSafeNoOp() {
        val s = HeadlessEditorSession()
        s.runScript(")")
        assertTrue(s.state.isEmpty)
        assertFalse(s.capabilities().hasSelection)
    }

    @Test
    fun selectionChipStringsAreLocalizedInRuAndEn() {
        val ru = uiStringsFor(LocaleDto.RU)
        val en = uiStringsFor(LocaleDto.EN)
        assertTrue(ru.selectLeft.isNotBlank() && ru.selectRight.isNotBlank())
        assertTrue(en.selectLeft.isNotBlank() && en.selectRight.isNotBlank())
    }
}
