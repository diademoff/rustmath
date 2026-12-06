package org.rustmath.editor

import androidx.compose.ui.ImageComposeScene
import androidx.compose.ui.unit.Density
import org.rustmath.model.AtomKindDto
import org.rustmath.model.CalcLineDto
import org.rustmath.model.ConditionalBranchDto
import org.rustmath.model.DisplayNodeDto
import org.rustmath.model.DisplayNodeKindDto
import org.rustmath.model.LocaleDto
import org.rustmath.model.PropertyRowDto
import org.rustmath.model.PropertySectionDto
import org.rustmath.model.SolveResponse
import org.rustmath.model.StepCardDto
import org.rustmath.model.StepDetailDto
import org.rustmath.model.TextSpanDto
import org.rustmath.model.TheoryCardDto
import org.rustmath.model.VerifySummaryDto
import org.rustmath.ui.i18n.uiStringsFor
import org.rustmath.ui.screens.StepsScreen
import org.rustmath.ui.theme.RustMathTheme
import org.rustmath.ui.theme.ThemeMode
import kotlin.test.Test
import kotlin.test.assertTrue

class StepsScreenV2RenderTest {
    private fun number(text: String) = DisplayNodeDto(DisplayNodeKindDto.Atom(AtomKindDto.NUMBER, text))

    private fun response() = SolveResponse(
        ok = true,
        problem = "x^2 = 9",
        methodId = "factor",
        methodLabel = "Factor",
        answer = "x = 3",
        answerSpans = listOf(TextSpanDto.Text("x = 3")),
        domain = "R",
        confidence = "proved",
        confidenceLabel = "Proved",
        verify = VerifySummaryDto(
            passed = true,
            stepCount = 2,
            overallConfidence = "proved",
            confidenceLabel = "Proved",
        ),
        structuredSections = listOf(
            PropertySectionDto(
                id = "props",
                title = "Properties",
                rows = listOf(PropertyRowDto("Degree", listOf(TextSpanDto.Text("2")))),
            ),
        ),
        branches = listOf(
            ConditionalBranchDto(
                conditionSpans = listOf(TextSpanDto.Text("if x > 0")),
                answerSpans = listOf(TextSpanDto.Text("x = 3")),
                domain = "x > 0",
                confidenceLabel = "Proved",
            ),
        ),
        steps = listOf(
            StepCardDto(
                index = 0,
                text = "Factor the difference of squares",
                before = "x^2",
                after = "(x - 3)(x + 3)",
                verified = true,
                confidence = "numeric",
                confidenceLabel = "Numeric",
                detail = StepDetailDto.Calculations(listOf(CalcLineDto(formula = number("2")))),
                substeps = listOf(
                    StepCardDto(index = 0, text = "Check the signs", after = "1", confidence = "numeric"),
                ),
            ),
            StepCardDto(
                index = 1,
                kind = "conclusion",
                text = "Solution",
                summarySpans = listOf(TextSpanDto.Text("x = 3")),
                verified = true,
                confidence = "proved",
                confidenceLabel = "Proved",
            ),
        ),
        theoryCards = mapOf(
            "rule" to TheoryCardDto(
                ruleId = "internal_secret_rule",
                explanation = "A product is zero when a factor is zero.",
                exampleAfterSpans = listOf(TextSpanDto.Text("x = 3")),
            ),
        ),
    )

    @Test
    fun rendersSummarySpansSectionsBranchesAndSubsteps() {
        listOf(false, true).forEach { expandAll ->
            val scene = ImageComposeScene(width = 480, height = 1200, density = Density(2f)) {
                RustMathTheme(themeMode = ThemeMode.LIGHT) {
                    StepsScreen(
                        response = response(),
                        selectedMethodIndex = 0,
                        strings = uiStringsFor(LocaleDto.EN),
                        onSelectMethod = {},
                        onCopySolution = {},
                        onBack = {},
                        expandAllSubstepsByDefault = expandAll,
                    )
                }
            }
            try {
                val image = scene.render()
                assertTrue(image.width > 0 && image.height > 0)
            } finally {
                scene.close()
            }
        }
    }
}
