package org.rustmath.editor

import kotlinx.serialization.encodeToString
import org.rustmath.editor.engine.EditorCommand
import org.rustmath.editor.headless.HeadlessEditorSession
import org.rustmath.editor.io.TextToAstParser
import org.rustmath.editor.model.EditorSnapshot
import org.rustmath.editor.model.EditorState
import org.rustmath.editor.model.IncompleteReason
import org.rustmath.editor.model.InputValidation
import org.rustmath.model.SolverJson
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class NonDestructiveBackspaceAndEditingTest {
    @Test
    fun backspaceAfterFractionDeletesRightmostLeafKeepingEmptyDenominatorOpenOneBeat() {
        val s = HeadlessEditorSession()
        s.runScript("a + b / c ->")
        assertEquals("a+Frac(b, c)|", s.toDebugTree())

        // 1st bs deletes only the single rightmost leaf `c`, keeping denominator open for 1 beat.
        s.runScript("bs")
        assertEquals("a+Frac(b, |)", s.toDebugTree())
        // 2nd bs unwraps the half-empty fraction preserving `b`.
        s.runScript("bs")
        assertEquals("a+b|", s.toDebugTree())
        assertEquals("{a+b}", s.toProtocol())
    }

    @Test
    fun backspaceOnEmptyDenominatorUnwrapsFractionPreservingNumerator() {
        val s = HeadlessEditorSession()
        s.runScript("2 x + 3 /")
        assertEquals("2x+Frac(3, |)", s.toDebugTree())

        s.runScript("bs")
        assertEquals("2x+3|", s.toDebugTree())
        assertEquals("{2x+3}", s.toProtocol())
    }

    @Test
    fun backspaceAtStartOfNonEmptyDenominatorMovesToNumeratorSafely() {
        val s = HeadlessEditorSession()
        s.runScript("a / b <- bs")
        assertEquals("Frac(a|, b)", s.toDebugTree())
        assertEquals("{frac({a},{b})}", s.toProtocol())
    }

    @Test
    fun backspaceAtStartOfNonEmptyNumeratorExitsBeforeFractionWithoutDataLoss() {
        val s = HeadlessEditorSession()
        s.runScript("a / b <- <- <- bs")
        assertEquals("|Frac(a, b)", s.toDebugTree())
        assertEquals("{frac({a},{b})}", s.toProtocol())
    }

    @Test
    fun backspaceAtStartOfSqrtRadicandUnwrapsSqrt() {
        val s = HeadlessEditorSession()
        s.runScript("sqrt x + 1 <- <- <- bs")
        assertEquals("|x+1", s.toDebugTree())
        assertEquals("{x+1}", s.toProtocol())
    }

    @Test
    fun backspaceAtStartOfCubeRootRadicandEditsDegreeThenUnwraps() {
        val s = HeadlessEditorSession()
        s.runScript("cbrt x + 1 <- <- <-")
        assertEquals("Root(3, |x+1)", s.toDebugTree())

        // 1st bs: enters degree after `3`
        s.runScript("bs")
        assertEquals("Root(3|, x+1)", s.toDebugTree())

        // 2nd bs: deletes `3` -> empty degree
        s.runScript("bs")
        assertEquals("Root(|, x+1)", s.toDebugTree())

        // 3rd bs: converts empty-degree NthRoot into plain Sqrt keeping `x+1`
        s.runScript("bs")
        assertEquals("Sqrt(|x+1)", s.toDebugTree())

        // 4th bs: unwraps Sqrt keeping `x+1`!
        s.runScript("bs")
        assertEquals("|x+1", s.toDebugTree())
        assertEquals("{x+1}", s.toProtocol())
    }

    @Test
    fun backspaceAtStartOfEmptyExponentUnwrapsPowerKeepingBase() {
        val s = HeadlessEditorSession()
        s.runScript("x ^ bs")
        assertEquals("x|", s.toDebugTree())
        assertEquals("{x}", s.toProtocol())
    }

    @Test
    fun backspaceAtStartOfParensAndAbsUnwrapsCleanly() {
        val s = HeadlessEditorSession()
        s.runScript("( x + 1 <- <- <- bs")
        assertEquals("|x+1", s.toDebugTree())

        val s2 = HeadlessEditorSession()
        s2.runScript("abs x - 2 <- <- <- bs")
        assertEquals("|x−2", s2.toDebugTree())
    }

    @Test
    fun backspaceOnEmptyNodeDeletesEmptyWrapperImmediately() {
        val s = HeadlessEditorSession()
        s.runScript("2 + sqrt -> bs")
        assertEquals("2+|", s.toDebugTree())
    }

    @Test
    fun backspaceInsideSystemRemovesExtraRowThenUnwrapsTwoRowSystem() {
        val s = HeadlessEditorSession()
        s.runScript("sys3 x = 1 down y = 2 down")
        assertEquals("Sys(x=1; y=2; |)", s.toDebugTree())

        // Removing empty 3rd row shrinks to 2x2
        s.runScript("bs")
        assertEquals("Sys(x=1; y=2|)", s.toDebugTree())

        // Clear 2nd row and backspace -> unwraps system preserving `x=1`
        s.runScript("bs bs bs bs")
        assertEquals("x=1|", s.toDebugTree())
        assertEquals("{x=1}", s.toProtocol())
    }

    @Test
    fun decimalPointCannotBeDuplicatedInSameNumber() {
        val s = HeadlessEditorSession()
        s.runScript("3 . 1 4 . 5")
        assertEquals("{3.145}", s.toProtocol())
    }

    @Test
    fun softValidationDistinguishesEmptyIncompleteAndReady() {
        val s = HeadlessEditorSession()
        assertIs<InputValidation.Empty>(s.validation())

        s.runScript("2 x +")
        val trailingOp = assertIs<InputValidation.Incomplete>(s.validation())
        assertEquals(IncompleteReason.TRAILING_OPERATOR, trailingOp.reason)

        s.runScript("3 =")
        val trailingRel = assertIs<InputValidation.Incomplete>(s.validation())
        assertEquals(IncompleteReason.TRAILING_RELATION, trailingRel.reason)

        s.runScript("1 /")
        val emptySlot = assertIs<InputValidation.Incomplete>(s.validation())
        assertEquals(IncompleteReason.EMPTY_SLOT, emptySlot.reason)
        assertTrue(emptySlot.firstEmptySlot != null)

        s.runScript("2")
        val ready = assertIs<InputValidation.Ready>(s.validation())
        assertEquals("{2x+3=frac({1},{2})}", ready.protocol)
    }

    @Test
    fun smartPasteHandlesPlainInfixAndBasicLatex() {
        val s1 = HeadlessEditorSession()
        s1.dispatch(EditorCommand.PasteText("x^2 - 5x + 6 = 0"))
        assertEquals("{x^2-5x+6=0}", s1.toProtocol())

        val s2 = HeadlessEditorSession()
        s2.dispatch(EditorCommand.PasteText("""\frac{\sqrt[3]{a+b}}{c}"""))
        assertEquals("{frac({root({3},{a+b})},{c})}", s2.toProtocol())

        val s3 = HeadlessEditorSession()
        s3.dispatch(EditorCommand.PasteText("(a+b)/c = 2"))
        assertEquals("{frac({a+b},{c})=2}", s3.toProtocol())
    }

    @Test
    fun editorSnapshotJsonPersistenceRoundTripsComplexTree() {
        val s = HeadlessEditorSession()
        s.runScript("( a + b ) / c -> / d up expand expand cbrt")
        val snapshot = s.state.snapshot()
        val encoded = SolverJson.codec.encodeToString(snapshot)
        val decoded = SolverJson.codec.decodeFromString<EditorSnapshot>(encoded)
        val restored = EditorState.fromSnapshot(decoded)
        assertEquals(s.state.root, restored.root)
        assertEquals(s.state.selection, restored.selection)
    }

    @Test
    fun displayParserBuildsExactStructuredNodesForRustAnswers() {
        val fracAst = TextToAstParser.parse("3/2")
        assertEquals(1, fracAst.size)
        assertIs<org.rustmath.editor.model.MathNode.Fraction>(fracAst.children[0])

        val radicalAst = TextToAstParser.parse("1 - sqrt(2), 1 + sqrt(2)")
        assertTrue(radicalAst.children.count { it is org.rustmath.editor.model.MathNode.Root && it.degree == null } == 2)

        val nthAst = TextToAstParser.parse("root(3, x^2 + 1)")
        val nth = assertIs<org.rustmath.editor.model.MathNode.Root>(nthAst.children[0])
        assertEquals("3", (nth.degree!!.children[0] as org.rustmath.editor.model.MathNode.Token).text)
        assertTrue(nth.radicand.children.any { it is org.rustmath.editor.model.MathNode.Sup })

        val intervalAst = TextToAstParser.parse("x ∈ (2, 3)")
        assertTrue(intervalAst.children.any { it is org.rustmath.editor.model.MathNode.Token && it.kind == org.rustmath.editor.model.TokenKind.LPAREN })
        assertTrue(intervalAst.children.any { it is org.rustmath.editor.model.MathNode.Token && it.kind == org.rustmath.editor.model.TokenKind.RPAREN })

        // Display prettifier collapses canonical `+ -` into clean subtraction `−`
        val pretty = TextToAstParser.parseForDisplay("6+x^2+-5*x = 0")
        assertTrue(pretty.children.any { it is org.rustmath.editor.model.MathNode.Token && it.text == "−" })
        val adjacentPlusMinus = pretty.children.windowed(2).any { (a, b) ->
            a is org.rustmath.editor.model.MathNode.Token && a.text == "+" &&
                b is org.rustmath.editor.model.MathNode.Token && b.text == "−"
        }
        assertTrue(!adjacentPlusMinus)
    }
}
