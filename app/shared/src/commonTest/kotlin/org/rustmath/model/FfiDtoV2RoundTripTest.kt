package org.rustmath.model

import kotlinx.serialization.encodeToString
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class FfiDtoV2RoundTripTest {
    private val x = DisplayNodeDto(DisplayNodeKindDto.Atom(AtomKindDto.SYMBOL, "x"))
    private val two = DisplayNodeDto(DisplayNodeKindDto.Atom(AtomKindDto.NUMBER, "2"))
    private val span = TextSpanDto.Text("plain")

    private inline fun <reified T> roundTrip(value: T): T =
        FfiJson.codec.decodeFromString(FfiJson.codec.encodeToString(value))

    private fun roundTripNode(kind: DisplayNodeKindDto): String {
        val encoded = FfiJson.codec.encodeToString(DisplayNodeDto(kind))
        assertEquals(kind, FfiJson.codec.decodeFromString<DisplayNodeDto>(encoded).node)
        return encoded
    }

    private fun subproof() = SubProofDto(
        problemDisplay = x,
        methodId = "m",
        methodLabel = "M",
        answerSpans = listOf(span),
        domain = "R",
        confidence = "proved",
        confidenceLabel = "proved",
    )

    @Test
    fun allTwentyTwoDisplayNodeKindsRoundTripWithKTag() {
        val kinds = listOf(
            DisplayNodeKindDto.Atom(AtomKindDto.SYMBOL, "x"),
            DisplayNodeKindDto.Sub(x, two),
            DisplayNodeKindDto.Unary(UnaryOpDto.NEG, x),
            DisplayNodeKindDto.PlusMinus(x, two),
            DisplayNodeKindDto.Add(listOf(x, two)),
            DisplayNodeKindDto.Mul(listOf(x, two)),
            DisplayNodeKindDto.Frac(x, two),
            DisplayNodeKindDto.Mixed(two, x, two),
            DisplayNodeKindDto.Pow(x, two),
            DisplayNodeKindDto.Root(two, x),
            DisplayNodeKindDto.Delimited(DelimKindDto.PAREN, x),
            DisplayNodeKindDto.Func("sin", 0, null, null, listOf(x)),
            DisplayNodeKindDto.Deriv(1, "x", x),
            DisplayNodeKindDto.Prime(1, x),
            DisplayNodeKindDto.Limit("x", two, LimitDirDto.LEFT, x),
            DisplayNodeKindDto.Integral(two, two, x, "x"),
            DisplayNodeKindDto.EvalBar(x, "x", two, two),
            DisplayNodeKindDto.Sigma("k", two, two, x),
            DisplayNodeKindDto.Matrix(MatrixDelimDto.BRACKET, 0, listOf(listOf(x))),
            DisplayNodeKindDto.Stack(StackDelimDto.BRACE, listOf(x)),
            DisplayNodeKindDto.IntervalSet(listOf(IntervalItemDto(EndpointDto.NegInf, EndpointDto.PosInf))),
            DisplayNodeKindDto.Binom(BinomKindDto.CHOOSE, two, x),
            DisplayNodeKindDto.Rel(RelOpDto.EQ, x, two),
        )
        assertEquals(23, kinds.size)
        kinds.forEach { kind ->
            val json = roundTripNode(kind)
            assertTrue(json.contains("\"k\":"), "Missing discriminant for $json")
        }

        val binom = roundTripNode(DisplayNodeKindDto.Binom(BinomKindDto.CHOOSE, two, x))
        assertTrue(binom.contains("\"k\":\"binom\""), binom)
        assertTrue(binom.contains("\"r\":"), "Binom must use field r: $binom")
    }

    @Test
    fun endpointsTextSpansAndDetailsRoundTrip() {
        listOf(
            EndpointDto.Finite(x, true),
            EndpointDto.NegInf,
            EndpointDto.PosInf,
        ).forEach { assertEquals(it, roundTrip<EndpointDto>(it)) }

        listOf(TextSpanDto.Text("plain"), TextSpanDto.Math(x))
            .forEach { assertEquals(it, roundTrip<TextSpanDto>(it)) }
    }

    @Test
    fun allSixStepDetailsAndThreeCaseItemsRoundTrip() {
        val details = listOf(
            StepDetailDto.Calculations(
                listOf(CalcLineDto(x, two, listOf(x), "0/0", "numeric", "numeric label")),
            ),
            StepDetailDto.DomainGuards(listOf(DomainGuardItemDto(x, listOf(two)))),
            StepDetailDto.SubProof(subproof()),
            StepDetailDto.CaseSplit(BranchConnectorDto.AND, listOf(CaseItemDto.ConditionalLeaf(0))),
            StepDetailDto.RootChecks(listOf(RootCheckItemDto(x, x, two, null, RootVerdictDto.VALID))),
            StepDetailDto.SignChart(
                SignChartDto(
                    "x",
                    listOf(CriticalPointDto(two, false, true, 1)),
                    listOf(SignIntervalDto(EndpointDto.NegInf, EndpointDto.PosInf, x, two, SignValueDto.POS, true)),
                ),
            ),
        )
        assertEquals(6, details.size)
        details.forEach { assertEquals(it, roundTrip<StepDetailDto>(it)) }

        val cases = listOf(
            CaseItemDto.Branch(x, subproof()),
            CaseItemDto.Group(listOf(span), listOf(CaseItemDto.ConditionalLeaf(0))),
            CaseItemDto.ConditionalLeaf(2),
        )
        assertEquals(3, cases.size)
        cases.forEach { assertEquals(it, roundTrip<CaseItemDto>(it)) }
    }

    @Test
    fun staticV1FallbackSolveErrorDecodes() {
        val fallback = """{"ok":false,"problem":"","method_id":"","method_label":"","answer":"","domain":"","steps":[],"alternatives":[],"verify":{"passed":false,"step_count":0,"overall_confidence":"none"},"error":{"code":"internal_render_error","message":"Internal solver error","detail":"bridge panic"}}"""
        val response = FfiJson.codec.decodeFromString<SolveResponse>(fallback)
        assertFalse(response.ok)
        assertEquals(ErrorCodeDto.INTERNAL_RENDER_ERROR, response.error?.code)
        assertEquals("bridge panic", response.error?.detail)
    }

    @Test
    fun solveRequestSerializesRustV2Defaults() {
        val encoded = FfiJson.codec.encodeToString(SolveRequest(protocolInput = "{2x=6}"))
        assertTrue(encoded.contains("\"area_mode\":false"), encoded)
        assertTrue(encoded.contains("\"allow_complex\":false"), encoded)
        assertTrue(encoded.contains("\"preview_only\":false"), encoded)
    }
}
