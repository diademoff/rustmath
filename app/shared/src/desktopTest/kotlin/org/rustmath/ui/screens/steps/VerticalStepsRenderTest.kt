package org.rustmath.ui.screens.steps

import androidx.compose.foundation.background
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.fillMaxSize
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.padding
import androidx.compose.material3.MaterialTheme
import androidx.compose.runtime.Composable
import androidx.compose.ui.ImageComposeScene
import androidx.compose.ui.Modifier
import androidx.compose.ui.layout.onGloballyPositioned
import androidx.compose.ui.unit.Density
import androidx.compose.ui.unit.IntSize
import androidx.compose.ui.unit.dp
import org.rustmath.bridge.NativeSolverClient
import org.rustmath.editor.io.TextToAstParser
import org.rustmath.model.AlternativeDto
import org.rustmath.model.AtomKindDto
import org.rustmath.model.CalcLineDto
import org.rustmath.model.CaseItemDto
import org.rustmath.model.DiffRoleDto
import org.rustmath.model.DisplayNodeDto
import org.rustmath.model.DisplayNodeKindDto
import org.rustmath.model.LocaleDto
import org.rustmath.model.RelOpDto
import org.rustmath.model.SolveRequest
import org.rustmath.model.SolveResponse
import org.rustmath.model.StepCardDto
import org.rustmath.model.StepDetailDto
import org.rustmath.model.SubProofDto
import org.rustmath.model.TextSpanDto
import org.rustmath.model.VerifySummaryDto
import org.rustmath.state.HistoryEntry
import org.rustmath.ui.i18n.uiStringsFor
import org.rustmath.ui.screens.LiveResultCard
import org.rustmath.ui.screens.StepsScreen
import org.rustmath.ui.theme.RustMathTheme
import org.rustmath.ui.theme.ThemeMode
import java.io.File
import kotlin.test.Test
import kotlin.test.assertFalse
import kotlin.test.assertTrue

/**
 * Headless Skia render and live native-bridge visual regression suite for the vertical
 * Material 3 steps experience across themes, locales, states, and drill-down overlays.
 */
class VerticalStepsRenderTest {
    private val galleryDir: File? = (System.getProperty("rustmath.gallery.outDir")
        ?: System.getenv("RUSTMATH_GALLERY_OUT_DIR"))
        ?.takeIf { it.isNotBlank() }
        ?.let { File(it).apply { mkdirs() } }

    private fun sym(name: String, diff: DiffRoleDto? = null) =
        DisplayNodeDto(DisplayNodeKindDto.Atom(AtomKindDto.SYMBOL, name), diff)

    private fun num(text: String, diff: DiffRoleDto? = null) =
        DisplayNodeDto(DisplayNodeKindDto.Atom(AtomKindDto.NUMBER, text), diff)

    private fun eq(left: DisplayNodeDto, right: DisplayNodeDto) =
        DisplayNodeDto(DisplayNodeKindDto.Rel(RelOpDto.EQ, left, right))

    private fun renderPng(
        name: String,
        width: Int = 824,
        height: Int = 1600,
        theme: ThemeMode = ThemeMode.LIGHT,
        content: @Composable () -> Unit,
    ): ByteArray {
        var measured = IntSize.Zero
        val scene = ImageComposeScene(width = width, height = height, density = Density(2f)) {
            RustMathTheme(themeMode = theme) {
                Box(
                    modifier = Modifier
                        .fillMaxSize()
                        .background(MaterialTheme.colorScheme.background)
                        .onGloballyPositioned { measured = it.size },
                ) {
                    content()
                }
            }
        }
        val bytes = try {
            val image = scene.render(nanoTime = 0L)
            assertTrue(image.width > 0 && image.height > 0, "Skia render failed for $name")
            image.encodeToData()?.bytes ?: ByteArray(0)
        } finally {
            scene.close()
        }
        assertTrue(measured.width > 0 && measured.height > 0, "Scene did not lay out for $name")
        assertTrue(bytes.size > 3_000, "Rendered PNG unexpectedly tiny for $name (${bytes.size} bytes)")
        galleryDir?.let { File(it, "$name.png").writeBytes(bytes) }
        return bytes
    }

    @Test
    fun guidedStepsScreenRendersAcrossThemesLocalesAndExpandModes() {
        val response = syntheticMultiMethodResponse()
        val lightEn = renderPng("steps_guided_light_en", theme = ThemeMode.LIGHT) {
            StepsScreen(response, 0, uiStringsFor(LocaleDto.EN), {}, {}, {})
        }
        val darkEn = renderPng("steps_guided_dark_en", theme = ThemeMode.DARK) {
            StepsScreen(response, 0, uiStringsFor(LocaleDto.EN), {}, {}, {})
        }
        val lightRu = renderPng("steps_guided_light_ru", theme = ThemeMode.LIGHT) {
            StepsScreen(response, 0, uiStringsFor(LocaleDto.RU), {}, {}, {})
        }
        val expandAllEn = renderPng("steps_expand_all_light_en", theme = ThemeMode.LIGHT) {
            StepsScreen(response, 0, uiStringsFor(LocaleDto.EN), {}, {}, {}, expandAllSubstepsByDefault = true)
        }

        assertFalse(lightEn.contentEquals(darkEn), "Light and dark renders must differ")
        assertFalse(lightEn.contentEquals(lightRu), "EN and RU renders must differ")
        assertFalse(lightEn.contentEquals(expandAllEn), "Guided spotlight and expand-all modes must differ")
    }

    @Test
    fun rowStatesFooterStatesAndGuideControlsProduceDistinctVisuals() {
        val strings = uiStringsFor(LocaleDto.EN)
        val row = StepSpineMapper.buildRows(syntheticMultiMethodResponse().steps).first()

        val collapsed = renderPng("row_collapsed", height = 420) {
            VerticalStepRow(row, false, false, 0, true, true, strings, {}, {}, {}, {}, {}, {})
        }
        val dimmed = renderPng("row_dimmed", height = 420) {
            VerticalStepRow(row, false, true, 0, true, true, strings, {}, {}, {}, {}, {}, {})
        }
        val expandedSlide1 = renderPng("row_expanded_slide1", height = 760) {
            VerticalStepRow(row, true, false, 1, true, true, strings, {}, {}, {}, {}, {}, {})
        }
        assertFalse(collapsed.contentEquals(dimmed), "Dimmed sibling scrim must visually soften collapsed row")
        assertFalse(collapsed.contentEquals(expandedSlide1), "Expanded transition pane must differ from collapsed row")

        val footerNormal = renderPng("footer_normal", height = 460) {
            SolutionFooterRow(
                answer = "x = 2, x = 3",
                answerSpans = listOf(TextSpanDto.Text("x = 2, x = 3")),
                alternativeForms = listOf("{2, 3}"),
                domain = "x ∈ ℝ",
                verified = true,
                confidence = "proved",
                confidenceLabel = "Proved",
                verifiedStepCount = 3,
                isSpotlighted = false,
                isDimmed = false,
                strings = strings,
                onClick = {},
                onDismissSpotlight = {},
            )
        }
        val footerSpotlight = renderPng("footer_spotlight", height = 460) {
            SolutionFooterRow(
                answer = "x = 2, x = 3",
                answerSpans = listOf(TextSpanDto.Text("x = 2, x = 3")),
                alternativeForms = listOf("{2, 3}"),
                domain = "x ∈ ℝ",
                verified = true,
                confidence = "proved",
                confidenceLabel = "Proved",
                verifiedStepCount = 3,
                isSpotlighted = true,
                isDimmed = false,
                strings = strings,
                onClick = {},
                onDismissSpotlight = {},
            )
        }
        assertFalse(footerNormal.contentEquals(footerSpotlight), "Spotlighted solution footer must differ")

        val ctrlInitial = renderPng("guide_initial", height = 220) {
            Box(Modifier.fillMaxWidth().padding(top = 12.dp)) {
                StepGuideControls(GuideControlsMode.INITIAL, strings, {}, {})
            }
        }
        val ctrlWalking = renderPng("guide_walking", height = 220) {
            Box(Modifier.fillMaxWidth().padding(top = 12.dp)) {
                StepGuideControls(GuideControlsMode.WALKING, strings, {}, {})
            }
        }
        val ctrlAtSolution = renderPng("guide_at_solution", height = 220) {
            Box(Modifier.fillMaxWidth().padding(top = 12.dp)) {
                StepGuideControls(GuideControlsMode.AT_SOLUTION, strings, {}, {})
            }
        }
        assertFalse(ctrlInitial.contentEquals(ctrlWalking))
        assertFalse(ctrlWalking.contentEquals(ctrlAtSolution))
    }

    @Test
    fun drilldownOverlayRendersAllFourTargetKindsInLightAndDark() {
        val strings = uiStringsFor(LocaleDto.RU)
        val targets = listOf(
            "drill_subproof" to StepDrilldownTarget.SubProofTarget(
                titleSpans = emptyList(),
                fallbackTitle = "Вычисление дискриминанта",
                proof = SubProofDto(
                    problemDisplay = eq(sym("D"), num("1")),
                    methodLabel = "Формула дискриминанта",
                    steps = listOf(StepCardDto(0, text = "Подставим коэффициенты", beforeDisplay = sym("D"), afterDisplay = num("1"))),
                    answerSpans = listOf(TextSpanDto.Text("D = 1")),
                ),
            ),
            "drill_casesplit" to StepDrilldownTarget.CaseSplitTarget(
                titleSpans = emptyList(),
                fallbackTitle = "Разбор случаев",
                detail = StepDetailDto.CaseSplit(
                    items = listOf(
                        CaseItemDto.Branch(
                            guard = eq(sym("x"), num("3")),
                            subproof = SubProofDto(
                                problemDisplay = eq(sym("x"), num("3")),
                                methodLabel = "Случай 1",
                                steps = listOf(StepCardDto(0, text = "Перенесём −3", afterDisplay = eq(sym("x"), num("3")))),
                                answerSpans = listOf(TextSpanDto.Text("x = 3")),
                            ),
                        ),
                    ),
                ),
            ),
            "drill_calculations" to StepDrilldownTarget.CalculationsTarget(
                titleSpans = emptyList(),
                fallbackTitle = "Промежуточные вычисления",
                lines = listOf(
                    CalcLineDto(lhs = sym("a"), formula = num("1")),
                    CalcLineDto(lhs = sym("b"), formula = num("-5")),
                    CalcLineDto(lhs = sym("c"), formula = num("6")),
                ),
            ),
            "drill_nested" to StepDrilldownTarget.NestedStepsTarget(
                titleSpans = emptyList(),
                fallbackTitle = "Подробные подшаги",
                steps = listOf(StepCardDto(0, text = "Сгруппируем слагаемые", beforeDisplay = sym("x"), afterDisplay = num("3"))),
            ),
        )

        for ((name, target) in targets) {
            val light = renderPng("${name}_light", height = 1000, theme = ThemeMode.LIGHT) {
                StepDrilldownOverlay(target, 2, strings, {}, {}, {}, {})
            }
            val dark = renderPng("${name}_dark", height = 1000, theme = ThemeMode.DARK) {
                StepDrilldownOverlay(target, 2, strings, {}, {}, {}, {})
            }
            assertFalse(light.contentEquals(dark), "Drilldown light/dark must differ for $name")
        }
    }

    @Test
    fun liveNativeRustProblemsRenderCleanlyOnVerticalStepsScreen() {
        val cases = listOf(
            "live_quadratic_ru" to SolveRequest(protocolInput = "{x^2-5*x+6=0}", locale = LocaleDto.RU),
            "live_quadratic_en" to SolveRequest(protocolInput = "{x^2-5*x+6=0}", locale = LocaleDto.EN),
            "live_inequality_ru" to SolveRequest(protocolInput = "{(x+1)*(x-3)^2>0}", locale = LocaleDto.RU),
            "live_fractions_en" to SolveRequest(protocolInput = "{frac({2},{3})*x+frac({1},{6})=frac({5},{6})}", locale = LocaleDto.EN),
            "live_plot_en" to SolveRequest(protocolInput = "{frac({1},{x-1})}", analysisMode = "function", locale = LocaleDto.EN),
        )
        for ((name, request) in cases) {
            val response = NativeSolverClient.solve(request)
            assertTrue(response.ok, "Native solve failed for $name: ${response.error}")
            renderPng("${name}_light", theme = ThemeMode.LIGHT) {
                StepsScreen(response, 0, uiStringsFor(request.locale), {}, {}, {})
            }
            if (name == "live_quadratic_ru") {
                renderPng("${name}_dark", theme = ThemeMode.DARK) {
                    StepsScreen(response, 0, uiStringsFor(request.locale), {}, {}, {})
                }
            }
        }
    }

    @Test
    fun texAnswersDomainAlternativeFormsAndCaseSplitsRenderCleanly() {
        val conic = NativeSolverClient.solve(SolveRequest("{x^2/4-y^2/9=1}", analysisMode = "conic", locale = LocaleDto.RU))
        assertTrue(conic.ok && conic.answerSpans.any { it is TextSpanDto.Math }, "Conic answer must use TeX spans")
        renderPng("live_conic_tex_ru_light", theme = ThemeMode.LIGHT) {
            StepsScreen(conic, 0, uiStringsFor(LocaleDto.RU), {}, {}, {}, expandAllSubstepsByDefault = true)
        }

        val funcRat = NativeSolverClient.solve(SolveRequest("{frac({x^2+1},{x-1})}", analysisMode = "function", locale = LocaleDto.RU))
        assertTrue(funcRat.ok && funcRat.structuredSections.isNotEmpty(), "Function analysis must emit structured sections")
        val funcDomainRow = funcRat.structuredSections.flatMap { it.rows }.firstOrNull { it.label == "Область" }
        assertTrue(
            funcDomainRow != null && funcDomainRow.valueSpans.any { it is TextSpanDto.Math },
            "Function analysis domain row must use TeX spans",
        )
        renderPng("live_func_domain_tex_ru_light", theme = ThemeMode.LIGHT) {
            StepsScreen(funcRat, 0, uiStringsFor(LocaleDto.RU), {}, {}, {}, expandAllSubstepsByDefault = true)
        }

        val rationalEq = NativeSolverClient.solve(SolveRequest("{frac({1},{x-1})=2}", locale = LocaleDto.RU))
        assertTrue(rationalEq.ok && rationalEq.domainSpans.any { it is TextSpanDto.Math }, "Restricted domain must use TeX spans")
        renderPng("live_rational_domain_tex_ru_light", theme = ThemeMode.LIGHT) {
            StepsScreen(rationalEq, 0, uiStringsFor(LocaleDto.RU), {}, {}, {}, expandAllSubstepsByDefault = true)
        }

        val fracAdd = NativeSolverClient.solve(SolveRequest("{frac({2},{3})+frac({5},{6})}", locale = LocaleDto.RU))
        assertTrue(fracAdd.ok && fracAdd.alternativeFormSpans.isNotEmpty(), "3/2 must emit TeX alternativeFormSpans")
        renderPng("live_frac_altforms_tex_ru_light", height = 900, theme = ThemeMode.LIGHT) {
            LiveResultCard(fracAdd, null, false, uiStringsFor(LocaleDto.RU), {})
        }
        val noReal = NativeSolverClient.solve(SolveRequest("{x^2+1=0}", locale = LocaleDto.RU))
        assertTrue(noReal.ok && noReal.answerSpans.any { it is TextSpanDto.Math }, "No real roots must render TeX empty set")
        assertTrue(noReal.domainSpans.any { it is TextSpanDto.Math }, "Real domain must render TeX R symbol")
        renderPng("live_noreal_tex_ru_light", height = 600, theme = ThemeMode.LIGHT) {
            LiveResultCard(noReal, null, false, uiStringsFor(LocaleDto.RU), {}, onApplyActionHint = {})
        }
        val histEntry = HistoryEntry(
            protocol = "{frac({2},{3})+frac({5},{6})}",
            answer = fracAdd.answer,
            methodLabel = fracAdd.methodLabel,
            root = TextToAstParser.parse("{frac({2},{3})+frac({5},{6})}"),
            answerSpans = fracAdd.answerSpans,
        )
        assertTrue(histEntry.answerSpans.any { it is TextSpanDto.Math })

        val param = NativeSolverClient.solve(SolveRequest("{x^2>a}", targetVar = "x", locale = LocaleDto.RU))
        assertTrue(param.ok && param.branches.isNotEmpty(), "Parametric inequality must emit branches")
        assertTrue(param.answerSpans.any { it is TextSpanDto.Math }, "Conditional answer must use TeX spans")
        val caseSplit = param.steps.mapNotNull { it.detail as? StepDetailDto.CaseSplit }.firstOrNull()
        if (caseSplit != null) {
            renderPng("live_param_casesplit_ru_light", height = 1400, theme = ThemeMode.LIGHT) {
                StepDrilldownOverlay(
                    target = StepDrilldownTarget.CaseSplitTarget(emptyList(), "Разбор случаев", caseSplit),
                    depth = 1,
                    strings = uiStringsFor(LocaleDto.RU),
                    onPop = {},
                    onCloseAll = {},
                    onOpenWhy = {},
                    onPushDrilldown = {},
                    branches = param.branches,
                )
            }
        }

        val lim = NativeSolverClient.solve(SolveRequest("{lim({0},{frac({sin({x})},{x})})}", locale = LocaleDto.EN))
        assertTrue(lim.ok, "0/0 limit must solve")
        val hasIndetDisplay = lim.steps.any { step ->
            (step.detail as? StepDetailDto.Calculations)?.lines?.any { it.indeterminateDisplay != null } == true
        }
        assertTrue(hasIndetDisplay, "0/0 limit must populate indeterminateDisplay")
        renderPng("live_limit_indet_en_light", theme = ThemeMode.LIGHT) {
            StepsScreen(lim, 0, uiStringsFor(LocaleDto.EN), {}, {}, {}, expandAllSubstepsByDefault = true)
        }
    }

    private fun syntheticMultiMethodResponse(): SolveResponse {
        val xSq = DisplayNodeDto(DisplayNodeKindDto.Pow(sym("x"), num("2")))
        fun negMul(k: String, diff: DiffRoleDto?) = DisplayNodeDto(
            DisplayNodeKindDto.Unary(
                org.rustmath.model.UnaryOpDto.NEG,
                DisplayNodeDto(DisplayNodeKindDto.Mul(listOf(num(k), sym("x")))),
            ),
            diff,
        )
        fun parenFactor(k: String, diff: DiffRoleDto?) = DisplayNodeDto(
            DisplayNodeKindDto.Delimited(
                org.rustmath.model.DelimKindDto.PAREN,
                DisplayNodeDto(
                    DisplayNodeKindDto.Add(
                        listOf(sym("x"), DisplayNodeDto(DisplayNodeKindDto.Unary(org.rustmath.model.UnaryOpDto.NEG, num(k)))),
                    ),
                ),
            ),
            diff,
        )
        val step0Before = eq(DisplayNodeDto(DisplayNodeKindDto.Add(listOf(xSq, negMul("5", DiffRoleDto.CANCELLED), num("6")))), num("0"))
        val step0Mid = eq(
            DisplayNodeDto(DisplayNodeKindDto.Add(listOf(xSq, negMul("3", DiffRoleDto.ADDED), negMul("2", DiffRoleDto.ADDED), num("6")))),
            num("0"),
        )
        val step0After = eq(
            DisplayNodeDto(DisplayNodeKindDto.Mul(listOf(parenFactor("3", DiffRoleDto.ADDED), parenFactor("2", DiffRoleDto.ADDED)))),
            num("0"),
        )
        return SolveResponse(
            ok = true,
            problem = "x^2 - 5x + 6 = 0",
            methodId = "factoring",
            methodLabel = "Factoring",
            answer = "x = 2, x = 3",
            answerSpans = listOf(TextSpanDto.Text("x = 2, x = 3")),
            alternativeForms = listOf("{2, 3}"),
            domain = "x ∈ ℝ",
            verified = true,
            confidence = "proved",
            confidenceLabel = "Proved",
            verify = VerifySummaryDto(passed = true, stepCount = 2, overallConfidence = "proved"),
            steps = listOf(
                StepCardDto(
                    index = 0,
                    text = "Factor the quadratic expression",
                    before = "x^2 - 5x + 6 = 0",
                    after = "(x - 3)(x - 2) = 0",
                    beforeDisplay = step0Before,
                    afterDisplay = step0After,
                    whyId = "quad_factor",
                    detail = StepDetailDto.SubProof(
                        SubProofDto(
                            problemDisplay = step0Before,
                            methodLabel = "Factor by grouping",
                            steps = listOf(StepCardDto(0, text = "Find two numbers with product 6 and sum -5", afterDisplay = step0Mid)),
                        ),
                    ),
                    substeps = listOf(
                        StepCardDto(0, text = "Write −5x as a difference", beforeDisplay = step0Before, afterDisplay = step0Mid),
                        StepCardDto(1, text = "Factor out the common binomial", beforeDisplay = step0Mid, afterDisplay = step0After),
                    ),
                ),
                StepCardDto(
                    index = 1,
                    text = "Set each factor equal to zero",
                    before = "(x - 3)(x - 2) = 0",
                    after = "x = 2, x = 3",
                    beforeDisplay = step0After,
                    afterDisplay = eq(sym("x"), num("2")),
                ),
            ),
            alternatives = listOf(
                AlternativeDto(methodId = "quadratic_formula", methodLabel = "Quadratic formula", answer = "x = 2, x = 3", verified = true),
            ),
        )
    }
}
