package org.rustmath.editor

import org.rustmath.editor.analysis.RowAnalyzer
import org.rustmath.editor.io.TextToAstParser
import org.rustmath.editor.model.MathNode
import org.rustmath.editor.model.TokenKind
import org.rustmath.model.LocaleDto
import org.rustmath.model.SolveResponse
import org.rustmath.model.SolverJson
import org.rustmath.model.StepCardDto
import org.rustmath.model.TheoryCardDto
import org.rustmath.ui.i18n.uiStringsFor
import org.rustmath.ui.screens.resolveTheory
import org.rustmath.ui.screens.whyVerificationText
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class WhyCardAndDisplayTest {
    private val stepWithWhy = """
        {
          "ok": true,
          "steps": [
            {
              "index": 0,
              "rule_id": "quad_factor_rational",
              "explain_key": "quad_factor",
              "text": "Factor the quadratic",
              "before": "x^2 - 5x + 6 = 0",
              "after": "(x - 3)(x - 2) = 0",
              "verified": true,
              "confidence": "proved",
              "why": {
                "rule_id": "quad_factor_rational",
                "formula": "a * b = 0 when a = 0 or b = 0",
                "explanation": "A product is zero exactly when one of its factors is zero.",
                "example_before": "(x - 3)(x - 2)",
                "example_after": "x = 3, x = 2"
              }
            }
          ]
        }
    """.trimIndent()

    @Test
    fun decodesWhyTheoryCardFromStepJson() {
        val response = SolverJson.codec.decodeFromString<SolveResponse>(stepWithWhy)
        assertTrue(response.ok)
        val why = assertNotNull(response.steps.single().why)
        assertEquals("quad_factor_rational", why.ruleId)
        assertEquals("a * b = 0 when a = 0 or b = 0", why.formula)
        assertTrue(why.explanation.contains("product is zero"))
        assertEquals("(x - 3)(x - 2)", why.exampleBefore)
        assertEquals("x = 3, x = 2", why.exampleAfter)
    }

    @Test
    fun legacyStepWithoutWhyDecodesToNull() {
        val legacy = """
            {
              "ok": true,
              "steps": [
                {
                  "index": 0,
                  "rule_id": "add_int",
                  "text": "Add the integers",
                  "before": "2 + 3",
                  "after": "5",
                  "verified": true,
                  "confidence": "proved"
                }
              ]
            }
        """.trimIndent()
        val response = SolverJson.codec.decodeFromString<SolveResponse>(legacy)
        assertNull(response.steps.single().why)
    }

    @Test
    fun whyFormulaAndExampleLabelsAreLocalized() {
        assertEquals("Rule formula", uiStringsFor(LocaleDto.EN).whyFormula)
        assertEquals("Формула правила", uiStringsFor(LocaleDto.RU).whyFormula)
        assertEquals("Worked example", uiStringsFor(LocaleDto.EN).whyExample)
        assertEquals("Разобранный пример", uiStringsFor(LocaleDto.RU).whyExample)
    }

    @Test
    fun whySheetPrefersTheoryCardLookupByWhyId() {
        val step = StepCardDto(
            whyId = "rule_a",
            why = TheoryCardDto(explanation = "inline"),
        )
        val cards = mapOf("rule_a" to TheoryCardDto(explanation = "from map"))
        val resolved = assertNotNull(resolveTheory(step, cards))
        assertEquals("from map", resolved.explanation)
    }

    @Test
    fun whySheetFallsBackToInlineTheoryWhenCardMissing() {
        val step = StepCardDto(whyId = "missing", why = TheoryCardDto(explanation = "inline"))
        val resolved = assertNotNull(resolveTheory(step, emptyMap()))
        assertEquals("inline", resolved.explanation)
    }

    @Test
    fun whyVerificationTextNeverExposesInternalRuleId() {
        val strings = uiStringsFor(LocaleDto.EN)
        val step = StepCardDto(
            ruleId = "internal_secret_rule",
            verified = true,
            confidence = "proved",
        )
        val footer = whyVerificationText(step, strings)
        assertEquals(strings.verifiedProved, footer)
        assertFalse(footer.contains(step.ruleId))
    }

    @Test
    fun whyVerificationTextPrefersProvidedConfidenceLabel() {
        val strings = uiStringsFor(LocaleDto.EN)
        val step = StepCardDto(verified = true, confidence = "numeric", confidenceLabel = "Numeric verified")
        assertEquals("Numeric verified", whyVerificationText(step, strings))
    }

    @Test
    fun parsesFactoredProductDisplay() {
        val root = TextToAstParser.parseForDisplay("(x - 3)(x - 2)")
        val analysis = RowAnalyzer.analyze(root)
        assertEquals(2, analysis.parenPairs.size)
        assertTrue(analysis.parenPairs.all { it.isRealPair })
        assertEquals(3, analysis.parenPairs[0].contentEnd - analysis.parenPairs[0].contentStart)
    }

    @Test
    fun parsesNumericTimesGroup() {
        val root = TextToAstParser.parseForDisplay("3(x + 1)")
        assertEquals("3", (root.children[0] as MathNode.Token).text)
        val analysis = RowAnalyzer.analyze(root)
        assertEquals(1, analysis.parenPairs.size)
        assertEquals(1, analysis.parenPairs[0].openIdx)
        assertEquals(5, analysis.parenPairs[0].closeIdx)
    }

    @Test
    fun parsesImplicitCoefficientProduct() {
        val root = TextToAstParser.parseForDisplay("2x")
        assertEquals(2, root.children.size)
        assertEquals("2", (root.children[0] as MathNode.Token).text)
        val variable = root.children[1] as MathNode.Token
        assertEquals(TokenKind.VARIABLE, variable.kind)
        assertEquals("x", variable.text)
    }

    @Test
    fun parsesSubtractionDisplay() {
        val root = TextToAstParser.parseForDisplay("a - b")
        assertEquals(3, root.children.size)
        val operator = root.children[1] as MathNode.Token
        assertEquals("−", operator.text)
        assertEquals("b", (root.children[2] as MathNode.Token).text)
    }

    @Test
    fun parsesSingleOverGroupFraction() {
        val root = TextToAstParser.parseForDisplay("1/(x + 1)")
        val fraction = root.children.single() as MathNode.Fraction
        assertEquals(1, fraction.num.children.size)
        assertEquals(3, fraction.den.children.size)
    }

    @Test
    fun parsesComplexImaginaryProduct() {
        val root = TextToAstParser.parseForDisplay("2 + 3*i")
        assertEquals(5, root.children.size)
        val times = root.children[3] as MathNode.Token
        assertEquals("·", times.text)
        assertEquals("i", (root.children[4] as MathNode.Token).text)
    }

    @Test
    fun parsesPrimeDerivativeFallback() {
        val root = TextToAstParser.parseForDisplay("y'(0)")
        val prime = root.children[1] as MathNode.Token
        assertEquals(TokenKind.POSTFIX, prime.kind)
        assertEquals("′", prime.text)
        assertEquals(TokenKind.LPAREN, (root.children[2] as MathNode.Token).kind)
    }

    @Test
    fun parsesSecondPrimeDerivativeFallback() {
        val root = TextToAstParser.parseForDisplay("y''(0)")
        val primes = root.children.filterIsInstance<MathNode.Token>().count { it.text == "′" }
        assertEquals(2, primes)
    }

    @Test
    fun parsesMatrixProtocolFallbackWithoutCrash() {
        val root = TextToAstParser.parseForDisplay("mat({mat_row({1},{2})},{mat_row({3},{4})})")
        assertTrue(root.children.single() is MathNode.MatrixNode)
    }
}
