package org.rustmath.ui

import androidx.compose.foundation.background
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.fillMaxSize
import androidx.compose.material3.MaterialTheme
import androidx.compose.ui.ImageComposeScene
import androidx.compose.ui.Modifier
import androidx.compose.ui.semantics.SemanticsProperties
import androidx.compose.ui.semantics.getOrNull
import androidx.compose.ui.unit.Density
import java.io.File
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertTrue
import org.rustmath.bridge.NativeSolverClient
import org.rustmath.model.LocaleDto
import org.rustmath.model.SolveRequest
import org.rustmath.ui.i18n.uiStringsFor
import org.rustmath.ui.plot.InteractivePlotCard
import org.rustmath.ui.plot.plotMathText
import org.rustmath.ui.theme.RustMathTheme
import org.rustmath.ui.theme.ThemeMode

class PlotMathLabelTest {
    @Test
    fun unitCircleUsesExactAnglesInSpeechAndInStepLinks() {
        for ((theme, locale) in listOf(ThemeMode.LIGHT to LocaleDto.RU, ThemeMode.DARK to LocaleDto.AR)) {
            val result = NativeSolverClient.solve(SolveRequest("{sin({x})=frac({1},{2})}", locale = locale))
            val plot = assertNotNull(result.plot)
            val strings = uiStringsFor(locale)
            val scene = ImageComposeScene(824, 1200, Density(2f)) {
                RustMathTheme(theme) {
                    ProvideAppLocale(locale) {
                        Box(Modifier.fillMaxSize().background(MaterialTheme.colorScheme.surface)) {
                            InteractivePlotCard(plot, strings, stepCount = result.steps.size, onOpenStep = {})
                        }
                    }
                }
            }
            try {
                scene.render(0L).use { image ->
                    System.getProperty("rustmath.gallery.outDir")?.let { dir ->
                        File(dir, "circle_${theme.name.lowercase()}.png").writeBytes(image.encodeToData()!!.bytes)
                    }
                }
            } finally {
                scene.close()
            }
            UiScene(locale = locale, theme = theme) {
                InteractivePlotCard(plot, strings, stepCount = result.steps.size, onOpenStep = {})
            }.use { ui ->
                ui.render()
                val speech = ui.nodes.flatMap { it.config.getOrNull(SemanticsProperties.ContentDescription).orEmpty() }
                val links = ui.nodes.filter { it.clickable }.flatMap { it.config.getOrNull(SemanticsProperties.Text).orEmpty() }
                for (line in listOf(speech.joinToString(), links.joinToString())) {
                    assertTrue("π/6" in line && "5π/6" in line, line)
                    assertFalse("*pi" in line, line)
                }
            }
        }
    }

    @Test
    fun exactCoefficientsRetainSignsGroupingAndPrecision() {
        for (n in 1..13) for (d in 2..17) {
            val coefficient = if (n == 1) "" else n.toString()
            for ((input, expected) in listOf(
                "($n/$d)*pi" to "${coefficient}π/$d",
                "(-$n/$d)*pi" to "−${coefficient}π/$d",
                "-$n/$d*pi" to "−${coefficient}π/$d",
                "x = ($n/$d)*pi + 2·pi" to "x = ${coefficient}π/$d + 2π",
            )) {
                assertEquals(expected, plotMathText(input))
                assertEquals(expected, plotMathText(expected))
            }
        }
        assertEquals("−π/6", plotMathText("-(1/6)*pi"))
        assertEquals("1/(6⋅π)", plotMathText("1/(6*pi)"))
        assertEquals("π/123456789012345678901", plotMathText("(1/123456789012345678901)*pi"))
        assertEquals("x² = −2", plotMathText("x^2 = -2"))
        for (label in listOf("pilot", "spiral", "(1/0)*pi", "صغرى (1, 2)", "P1", "3,14")) {
            assertEquals(label, plotMathText(label))
        }
    }
}
