package org.rustmath.editor

import androidx.compose.ui.ImageComposeScene
import androidx.compose.ui.unit.Density
import org.rustmath.model.AlternativeDto
import org.rustmath.model.LocaleDto
import org.rustmath.model.SolveResponse
import org.rustmath.model.VerifySummaryDto
import org.rustmath.ui.i18n.uiStringsFor
import org.rustmath.ui.screens.StepsScreen
import org.rustmath.ui.theme.RustMathTheme
import org.rustmath.ui.theme.ThemeMode
import kotlin.test.Test
import kotlin.test.assertTrue

class StepsScreenAlternativeFormsRenderTest {
    @Test
    fun stepsScreenRendersPrimaryAndAlternativeMethodAlternativeForms() {
        val response = SolveResponse(
            ok = true,
            problem = "2x = 7",
            methodId = "linear_isolate",
            methodLabel = "Isolate variable",
            answer = "7/2",
            alternativeForms = listOf("3 1/2", "3.5"),
            domain = "R",
            alternatives = listOf(
                AlternativeDto(
                    methodId = "alt",
                    methodLabel = "Alternative",
                    answer = "1/3",
                    alternativeForms = listOf("≈ 0.333333"),
                ),
            ),
            verify = VerifySummaryDto(passed = true, stepCount = 1, overallConfidence = "proved"),
        )

        listOf(0, 1).forEach { methodIdx ->
            val scene = ImageComposeScene(
                width = 480,
                height = 800,
                density = Density(2f),
            ) {
                RustMathTheme(themeMode = ThemeMode.LIGHT) {
                    StepsScreen(
                        response = response,
                        selectedMethodIndex = methodIdx,
                        strings = uiStringsFor(LocaleDto.EN),
                        onSelectMethod = {},
                        onCopySolution = {},
                        onBack = {},
                    )
                }
            }
            try {
                val img = scene.render()
                assertTrue(img.width > 0 && img.height > 0)
            } finally {
                scene.close()
            }
        }
    }
}
