package org.rustmath.ui.screens.steps

import androidx.compose.foundation.background
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.fillMaxSize
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.shape.RoundedCornerShape
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Surface
import androidx.compose.runtime.Composable
import androidx.compose.ui.ImageComposeScene
import androidx.compose.ui.Modifier
import androidx.compose.ui.layout.onGloballyPositioned
import androidx.compose.ui.unit.Density
import androidx.compose.ui.unit.IntSize
import androidx.compose.ui.unit.dp
import org.rustmath.bridge.NativeSolverClient
import org.rustmath.model.LocaleDto
import org.rustmath.model.SolveRequest
import org.rustmath.model.StepCardDto
import org.rustmath.model.TextSpanDto
import org.rustmath.model.TheoryCardDto
import org.rustmath.ui.i18n.uiStringsFor
import org.rustmath.ui.screens.WhySheetContent
import org.rustmath.ui.screens.hasSubstantiveWhy
import org.rustmath.ui.screens.resolveTheory
import org.rustmath.ui.theme.RustMathTheme
import org.rustmath.ui.theme.ThemeMode
import java.io.File
import kotlin.test.Test
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

/**
 * Headless Skia visual & contract regression suite for `WhySheet` across 12 live solved
 * problem families (declarative + kernel rules, EN + RU, Light + Dark).
 */
class WhySheetRenderTest {
    private val galleryDir: File? = (System.getProperty("rustmath.gallery.outDir")
        ?: System.getenv("RUSTMATH_GALLERY_OUT_DIR"))
        ?.takeIf { it.isNotBlank() }
        ?.let { File(it).apply { mkdirs() } }

    private fun renderSheetPng(
        name: String,
        theme: ThemeMode = ThemeMode.LIGHT,
        height: Int = 1400,
        content: @Composable () -> Unit,
    ): ByteArray {
        var measured = IntSize.Zero
        val scene = ImageComposeScene(width = 824, height = height, density = Density(2f)) {
            RustMathTheme(themeMode = theme) {
                Box(
                    modifier = Modifier
                        .fillMaxSize()
                        .background(MaterialTheme.colorScheme.scrim.copy(alpha = 0.2f))
                        .padding(top = 40.dp)
                        .onGloballyPositioned { measured = it.size },
                ) {
                    Surface(
                        shape = RoundedCornerShape(topStart = 28.dp, topEnd = 28.dp),
                        color = MaterialTheme.colorScheme.surfaceContainerLow,
                        modifier = Modifier.fillMaxWidth(),
                    ) {
                        content()
                    }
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
    fun twelveLiveSolvedFamiliesResolveCompleteWhyCardsAndRenderCleanly() {
        val cases = listOf(
            "why_frac_add_ru" to SolveRequest(protocolInput = "{frac({2},{3})+frac({5},{6})}", locale = LocaleDto.RU),
            "why_mixed_add_ru" to SolveRequest(protocolInput = "{mfrac({2},{1},{3})+frac({1},{6})}", locale = LocaleDto.RU),
            "why_quad_formula_ru" to SolveRequest(protocolInput = "{x^2-5*x+6=0}", method = "quadratic_formula", locale = LocaleDto.RU),
            "why_quad_factor_en" to SolveRequest(protocolInput = "{x^2-5*x+6=0}", method = "quadratic_factoring", locale = LocaleDto.EN),
            "why_quad_vieta_ru" to SolveRequest(protocolInput = "{x^2-5*x+6=0}", method = "quadratic_vieta", locale = LocaleDto.RU),
            "why_linear_div_ru" to SolveRequest(protocolInput = "{3*x=12}", locale = LocaleDto.RU),
            "why_trig_basic_ru" to SolveRequest(protocolInput = "{sin({x})=frac({1},{2})}", locale = LocaleDto.RU),
            "why_trig_basic_en" to SolveRequest(protocolInput = "{sin({x})=frac({1},{2})}", locale = LocaleDto.EN),
            "why_func_rat_ru" to SolveRequest(protocolInput = "{frac({x^2+1},{x-1})}", analysisMode = "function", locale = LocaleDto.RU),
            "why_conic_hyp_ru" to SolveRequest(protocolInput = "{x^2/4-y^2/9=1}", analysisMode = "conic", locale = LocaleDto.RU),
            "why_ode_sep_ru" to SolveRequest(protocolInput = "{derivation_prime({y})=3*y}", locale = LocaleDto.RU),
            "why_complex_ru" to SolveRequest(protocolInput = "{(1+2*imag({}))*(3-imag({}))}", locale = LocaleDto.RU),
            "why_limit_00_en" to SolveRequest(protocolInput = "{lim({0},{frac({sin({x})},{x})})}", locale = LocaleDto.EN),
        )

        for ((name, request) in cases) {
            val response = NativeSolverClient.solve(request)
            assertTrue(response.ok, "Native solve failed for $name: ${response.error}")
            assertTrue(response.steps.isNotEmpty(), "Expected at least one step for $name")

            val trivialNoWhy = setOf(
                "quad_identify_coeffs",
                "kernel_identify_coeffs",
                "kernel_unsupported",
                "kernel_final_canonical",
                "kernel_eval_exact_arith",
                "add",
                "sub",
                "mul",
                "div",
                "kernel_normalize_expr",
                "kernel_normalize_sides",
                "kernel_verify_answer",
                "system_augment",
                "system_extract",
            )
            val allSteps = collectSteps(response.steps)
            val rows = StepSpineMapper.buildRows(response.steps, response.theoryCards)
            for (step in allSteps) {
                val isTrivial = step.ruleId in trivialNoWhy || step.explainKey in trivialNoWhy
                if (isTrivial) {
                    assertNull(step.whyId, "Trivial step ${step.ruleId} for $name must not emit whyId")
                    assertFalse(hasSubstantiveWhy(step, response.theoryCards), "Trivial step ${step.ruleId} must hide Why")
                    continue
                }
                val theory = resolveTheory(step, response.theoryCards)
                assertNotNull(theory, "Missing theory card for $name step rule=${step.ruleId} explain=${step.explainKey}")
                assertTrue(
                    theory.formulaSpans.any { it is TextSpanDto.Math },
                    "Theory card ${theory.ruleId} for $name must have TeX math in formulaSpans",
                )
                assertTrue(
                    theory.explanationSpans.isNotEmpty() || theory.explanation.isNotBlank(),
                    "Theory card ${theory.ruleId} for $name must have explanation prose",
                )
            }
            if (name in setOf("why_quad_formula_ru", "why_quad_vieta_ru")) {
                val identifyRow = rows.first { it.step.ruleId == "quad_identify_coeffs" }
                assertNull(identifyRow.slides.first().whyStep, "quad_identify_coeffs must hide the Why button")
            }

            // Pick a rich substantive step (prefer discriminant, zero product, or first step with theory).
            val targetStep = allSteps.firstOrNull {
                it.ruleId in setOf("quad_discriminant", "quad_zero_product", "divide_leading_coeff")
            } ?: allSteps.first { hasSubstantiveWhy(it, response.theoryCards) }
            val strings = uiStringsFor(request.locale)
            val light = renderSheetPng("${name}_light", theme = ThemeMode.LIGHT) {
                WhySheetContent(targetStep, response.theoryCards, strings)
            }
            if (name in setOf("why_frac_add_ru", "why_quad_formula_ru", "why_conic_hyp_ru")) {
                val dark = renderSheetPng("${name}_dark", theme = ThemeMode.DARK) {
                    WhySheetContent(targetStep, response.theoryCards, strings)
                }
                assertFalse(light.contentEquals(dark), "Light and dark WhySheet must differ for $name")
            }
        }
    }

    @Test
    fun substepDoesNotInheritUnrelatedParentWhyCard() {
        val parent = StepCardDto(
            index = 0,
            ruleId = "quad_formula",
            whyId = "quad_formula",
            text = "Apply quadratic formula",
            substeps = listOf(
                StepCardDto(index = 0, ruleId = "other_rule", whyId = null, text = "Substep without own card"),
                StepCardDto(index = 1, ruleId = "quad_formula", whyId = null, text = "Substep with same rule"),
            ),
        )
        val rows = StepSpineMapper.buildRows(listOf(parent))
        assertNull(rows[0].slides[0].whyStep, "Different ruleId substep must NOT inherit unrelated parent whyStep")
        assertNotNull(rows[0].slides[1].whyStep, "Same ruleId substep may inherit parent whyStep")
    }

    @Test
    fun whyButtonHiddenWhenTheoryMissingOrExplanationBlank() {
        val steps = listOf(
            StepCardDto(index = 0, ruleId = "dangling", whyId = "dangling", text = "Missing card"),
            StepCardDto(index = 1, ruleId = "empty_expl", whyId = "empty_expl", text = "Blank card"),
            StepCardDto(index = 2, ruleId = "valid_rule", whyId = "valid_rule", text = "Real rule"),
        )
        val cards = mapOf(
            "empty_expl" to TheoryCardDto(ruleId = "empty_expl", formula = "x = x", explanation = "   "),
            "valid_rule" to TheoryCardDto(ruleId = "valid_rule", formula = "D = b^2 - 4ac", explanation = "Discriminant rule"),
        )
        val rows = StepSpineMapper.buildRows(steps, cards)
        assertNull(rows[0].slides[0].whyStep, "Step with dangling whyId must hide Why button")
        assertNull(rows[1].slides[0].whyStep, "Step with blank theory explanation must hide Why button")
        assertNotNull(rows[2].slides[0].whyStep, "Step with substantive theory explanation must show Why button")
    }

    private fun collectSteps(steps: List<StepCardDto>): List<StepCardDto> =
        steps.flatMap { step -> listOf(step) + collectSteps(step.substeps) }
}
