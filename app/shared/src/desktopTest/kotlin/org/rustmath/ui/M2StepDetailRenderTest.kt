package org.rustmath.ui

import androidx.compose.foundation.background
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.padding
import androidx.compose.runtime.Composable
import androidx.compose.runtime.CompositionLocalProvider
import androidx.compose.ui.ImageComposeScene
import androidx.compose.ui.Modifier
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.layout.onGloballyPositioned
import androidx.compose.ui.unit.Density
import androidx.compose.ui.unit.IntSize
import androidx.compose.ui.unit.dp
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue
import org.rustmath.model.AtomKindDto
import org.rustmath.model.CaseItemDto
import org.rustmath.model.ConditionalBranchDto
import org.rustmath.model.CriticalPointDto
import org.rustmath.model.DisplayNodeDto
import org.rustmath.model.DisplayNodeKindDto
import org.rustmath.model.EndpointDto
import org.rustmath.model.LocaleDto
import org.rustmath.model.RootCheckItemDto
import org.rustmath.model.RootVerdictDto
import org.rustmath.model.SignChartDto
import org.rustmath.model.SignIntervalDto
import org.rustmath.model.SignValueDto
import org.rustmath.model.StepCardDto
import org.rustmath.model.StepDetailDto
import org.rustmath.model.SubProofDto
import org.rustmath.model.TextSpanDto
import org.rustmath.ui.i18n.uiStringsFor
import org.rustmath.ui.math.LocalFormulaLocale
import org.rustmath.ui.screens.ConditionalBranchesView
import org.rustmath.ui.screens.NumberLineSignChartView
import org.rustmath.ui.screens.RootCheckView
import org.rustmath.ui.screens.signSymbol
import org.rustmath.ui.screens.steps.CaseSplitDrilldownContent
import org.rustmath.ui.theme.RustMathTheme
import org.rustmath.ui.theme.ThemeMode

/** Headless Skia render coverage for the M2 step-detail views. */
class M2StepDetailRenderTest {
    private fun atom(text: String) = DisplayNodeDto(DisplayNodeKindDto.Atom(AtomKindDto.SYMBOL, text))

    private fun number(text: String) = DisplayNodeDto(DisplayNodeKindDto.Atom(AtomKindDto.NUMBER, text))

    private fun finite(value: String, inclusive: Boolean) = EndpointDto.Finite(number(value), inclusive)

    private val chart = SignChartDto(
        variable = "x",
        points = listOf(
            CriticalPointDto(value = number("-1"), isPole = true),
            CriticalPointDto(value = number("2"), included = true, multiplicity = 2),
        ),
        intervals = listOf(
            SignIntervalDto(
                lower = EndpointDto.NegInf,
                upper = finite("-1", false),
                testPoint = number("-2"),
                testValue = number("3"),
                sign = SignValueDto.POS,
            ),
            SignIntervalDto(
                lower = finite("-1", false),
                upper = finite("2", true),
                testPoint = number("0"),
                testValue = number("-4"),
                sign = SignValueDto.NEG,
                selected = true,
            ),
            SignIntervalDto(
                lower = finite("2", true),
                upper = EndpointDto.PosInf,
                testPoint = number("3"),
                testValue = number("5"),
                sign = SignValueDto.POS,
                selected = true,
            ),
        ),
    )

    private val checks = listOf(
        RootCheckItemDto(candidate = number("2"), lhsEval = number("4"), rhsEval = number("4"), verdict = RootVerdictDto.VALID),
        RootCheckItemDto(candidate = number("-1"), lhsEval = number("1"), rhsEval = number("2"), verdict = RootVerdictDto.EXTRANEOUS_MISMATCH),
        RootCheckItemDto(candidate = number("0"), violatedGuard = atom("x"), verdict = RootVerdictDto.DOMAIN_VIOLATION),
    )

    private val branches = listOf(
        ConditionalBranchDto(
            conditionSpans = listOf(TextSpanDto.Text("x > 0")),
            steps = listOf(StepCardDto(index = 0, text = "isolate", afterDisplay = number("2"))),
            answerSpans = listOf(TextSpanDto.Text("x = 2")),
            domain = "x > 0",
            confidence = "numeric",
            confidenceLabel = "Numeric",
        ),
    )

    private fun caseSplitStep() = StepCardDto(
        index = 0,
        text = "split",
        afterDisplay = number("1"),
        detail = StepDetailDto.CaseSplit(
            items = listOf(
                CaseItemDto.Branch(
                    guard = atom("x"),
                    subproof = SubProofDto(
                        problemDisplay = atom("x"),
                        methodLabel = "case",
                        steps = listOf(StepCardDto(index = 1, text = "reduce", afterDisplay = number("1"))),
                        answerSpans = listOf(TextSpanDto.Text("x = 1")),
                        domain = "x > 0",
                        confidenceLabel = "Numeric",
                    ),
                ),
                CaseItemDto.ConditionalLeaf(branchIndex = 0),
            ),
        ),
    )

    private fun assertRenders(locale: LocaleDto, content: @Composable () -> Unit) {
        var measured = IntSize.Zero
        val scene = ImageComposeScene(width = 900, height = 1600, density = Density(2f)) {
            RustMathTheme(themeMode = ThemeMode.LIGHT) {
                CompositionLocalProvider(LocalFormulaLocale provides locale) {
                    Column(
                        modifier = Modifier
                            .background(Color.White)
                            .padding(8.dp)
                            .onGloballyPositioned { measured = it.size },
                    ) {
                        content()
                    }
                }
            }
        }
        try {
            val image = scene.render(nanoTime = 0L)
            assertTrue(image.width > 0 && image.height > 0, "Skia render failed for $locale")
        } finally {
            scene.close()
        }
        assertTrue(measured.width > 0 && measured.height > 0, "Content did not lay out for $locale")
    }

    @Test
    fun numberLineRendersInRussianAndEnglish() {
        for (locale in listOf(LocaleDto.RU, LocaleDto.EN)) {
            assertRenders(locale) { NumberLineSignChartView(chart, uiStringsFor(locale)) }
        }
    }

    @Test
    fun rootChecksRenderAllVerdicts() {
        assertRenders(LocaleDto.EN) { RootCheckView(checks, uiStringsFor(LocaleDto.EN)) }
        assertRenders(LocaleDto.RU) { RootCheckView(checks, uiStringsFor(LocaleDto.RU)) }
    }

    @Test
    fun conditionalBranchesRenderStepsAnswerAndDomain() {
        assertRenders(LocaleDto.EN) {
            ConditionalBranchesView(branches, uiStringsFor(LocaleDto.EN), onOpenWhy = {}, onOpenDrilldown = {})
        }
    }

    @Test
    fun caseSplitBranchRendersFullSubProof() {
        assertRenders(LocaleDto.EN) {
            CaseSplitDrilldownContent(
                caseSplitStep().detail as StepDetailDto.CaseSplit,
                branches, null, uiStringsFor(LocaleDto.EN), onOpenWhy = {}, onPushDrilldown = {},
            )
        }
    }

    @Test
    fun signSymbolsMatchVisualSemantics() {
        assertEquals("+", signSymbol(SignValueDto.POS))
        assertEquals("\u2212", signSymbol(SignValueDto.NEG))
        assertEquals("\u2205", signSymbol(SignValueDto.UNDEFINED))
    }

    @Test
    fun verdictBadgesAreLocalized() {
        assertEquals("Подходит", uiStringsFor(LocaleDto.RU).rootCheckValid)
        assertEquals("Посторонний корень", uiStringsFor(LocaleDto.RU).rootCheckExtraneous)
        assertEquals("Вне ОДЗ", uiStringsFor(LocaleDto.RU).rootCheckOutsideDomain)
        assertEquals("Valid", uiStringsFor(LocaleDto.EN).rootCheckValid)
        assertEquals("Extraneous", uiStringsFor(LocaleDto.EN).rootCheckExtraneous)
        assertEquals("Outside domain", uiStringsFor(LocaleDto.EN).rootCheckOutsideDomain)
    }
}
