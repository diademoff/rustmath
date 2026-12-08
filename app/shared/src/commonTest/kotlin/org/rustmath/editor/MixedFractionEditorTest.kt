package org.rustmath.editor

import org.rustmath.editor.engine.EditorCommand
import org.rustmath.editor.headless.HeadlessEditorSession
import org.rustmath.editor.headless.KeyId
import org.rustmath.editor.io.ProtocolSerializer
import org.rustmath.editor.io.TextToAstParser
import org.rustmath.editor.model.MathNode
import org.rustmath.export.LatexDisplayFormatter
import org.rustmath.model.AtomKindDto
import org.rustmath.model.DisplayNodeDto
import org.rustmath.model.DisplayNodeKindDto
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

class MixedFractionEditorTest {
    @Test
    fun typingIntegerThenMixedFractionPromotesWholePartAndFocusesNumerator() {
        val s = HeadlessEditorSession()
        s.runScript("2 mfrac 1 down 3 right")
        assertEquals("{mfrac({2},{1},{3})}", s.toProtocol())
        assertEquals("MFrac(2, 1, 3)|", s.toDebugTree())
    }

    @Test
    fun mixedFractionWithoutPrecedingDigitsFocusesWholeSlotFirst() {
        val s = HeadlessEditorSession()
        s.runScript("mfrac 3 right 2 down 5 right + 1 / 5")
        assertEquals("{mfrac({3},{2},{5})+frac({1},{5})}", s.toProtocol())
    }

    @Test
    fun longPressOnFractionKeyInsertsMixedFraction() {
        val s = HeadlessEditorSession()
        s.runScript("4 lp:frac:0 1 down 2")
        assertEquals("{mfrac({4},{1},{2})}", s.toProtocol())
    }

    @Test
    fun navigationAndBackspaceUnwrapMixedFractionGracefully() {
        val s = HeadlessEditorSession()
        s.runScript("2 mfrac")
        // Empty numerator & denominator -> backspace unwraps back to `2`.
        s.dispatch(EditorCommand.Backspace)
        assertEquals("{2}", s.toProtocol())

        // Empty whole part with populated fraction -> backspace converts MixedFraction to Fraction.
        val s2 = HeadlessEditorSession()
        s2.runScript("mfrac right 1 down 3 left left left left bs")
        assertIs<MathNode.Fraction>(s2.state.root.children.single())
        assertEquals("{frac({1},{3})}", s2.toProtocol())
    }

    @Test
    fun protocolRoundTripAndLatexFormattingWorkForMixedFraction() {
        val parsed = TextToAstParser.parse("{mfrac({2},{1},{3})+frac({1},{6})}")
        assertIs<MathNode.MixedFraction>(parsed.children.first())
        assertEquals("{mfrac({2},{1},{3})+frac({1},{6})}", ProtocolSerializer.serialize(parsed))

        val display = DisplayNodeDto(
            DisplayNodeKindDto.Mixed(
                whole = DisplayNodeDto(DisplayNodeKindDto.Atom(AtomKindDto.NUMBER, "2")),
                num = DisplayNodeDto(DisplayNodeKindDto.Atom(AtomKindDto.NUMBER, "1")),
                den = DisplayNodeDto(DisplayNodeKindDto.Atom(AtomKindDto.NUMBER, "3")),
            ),
        )
        assertEquals("2\\frac{1}{3}", LatexDisplayFormatter.node(display))
    }

    @Test
    fun mixedFractionKeyAvailableOnFunctionsSheet() {
        val s = HeadlessEditorSession()
        s.tap(KeyId.DIGIT_5)
        s.tap(KeyId.MIXED_FRACTION)
        s.tap(KeyId.DIGIT_3)
        s.dispatch(EditorCommand.MoveDown)
        s.tap(KeyId.DIGIT_4)
        assertEquals("{mfrac({5},{3},{4})}", s.toProtocol())
    }
}
