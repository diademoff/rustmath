package org.rustmath.ui

import androidx.compose.foundation.ScrollState
import androidx.compose.foundation.background
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.Row
import androidx.compose.foundation.layout.fillMaxSize
import androidx.compose.foundation.layout.size
import androidx.compose.material3.MaterialTheme
import androidx.compose.runtime.Composable
import androidx.compose.ui.ImageComposeScene
import androidx.compose.ui.Modifier
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.layout.onSizeChanged
import androidx.compose.ui.unit.Density
import androidx.compose.ui.unit.dp
import java.io.ByteArrayInputStream
import java.io.File
import javax.imageio.ImageIO
import kotlin.test.Test
import kotlin.test.assertTrue
import org.rustmath.bridge.NativeSolverClient
import org.rustmath.model.LocaleDto
import org.rustmath.model.SolveRequest
import org.rustmath.model.TextSpanDto
import org.rustmath.ui.i18n.uiStringsFor
import org.rustmath.ui.screens.LiveResultCard
import org.rustmath.ui.screens.StepsScreen
import org.rustmath.ui.screens.steps.SolutionFooterRow
import org.rustmath.ui.theme.RustMathTheme
import org.rustmath.ui.theme.ThemeMode

class AnswerFlowTest {
    private val themes = listOf(ThemeMode.LIGHT, ThemeMode.DARK)

    private fun render(name: String?, theme: ThemeMode, width: Int, scale: Float, content: @Composable () -> Unit): ByteArray {
        val scene = ImageComposeScene(width, 1880, Density(2f, scale)) {
            RustMathTheme(theme) {
                Box(Modifier.fillMaxSize().background(MaterialTheme.colorScheme.surface)) { content() }
            }
        }
        try {
            return scene.render(0L).use { image ->
                val pixels = image.encodeToData()!!.bytes
                if (name != null) System.getProperty("rustmath.gallery.outDir")?.let { dir ->
                    File(dir, "${name}_${theme.name.lowercase()}.png").writeBytes(pixels)
                }
                pixels
            }
        } finally {
            scene.close()
        }
    }

    @Test
    fun periodicAlternativesCanWrapInTheFooter() {
        val response = NativeSolverClient.solve(SolveRequest("{sin({x})=frac({1},{2})}", locale = LocaleDto.RU))
        val strings = uiStringsFor(LocaleDto.RU)
        assertTrue(response.ok && response.answerSpans.any { it is TextSpanDto.Math })
        val first = response.answerSpans.takeWhile { it !is TextSpanDto.Text || !it.text.contains("или") }
        assertTrue(first.size in 1 until response.answerSpans.lastIndex, "No alternatives in ${response.answerSpans}")
        for (theme in themes) {
            render("periodic", theme, 824, 1f) { StepsScreen(response, 0, strings, {}, {}, {}) }
            fun footer(spans: List<TextSpanDto>, name: String? = null): Pair<Int, ByteArray> {
                var height = 0
                val pixels = render(name, theme, 640, 1.35f) {
                    SolutionFooterRow(
                        answer = response.answer, answerSpans = spans, alternativeForms = emptyList(),
                        domain = "", verified = false, confidence = "", confidenceLabel = "", verifiedStepCount = 0,
                        isSpotlighted = false, isDimmed = false, strings = strings, onClick = {}, onDismissSpotlight = {},
                        modifier = Modifier.onSizeChanged { height = it.height },
                    )
                }
                return height to pixels
            }
            val (bothHeight, actual) = footer(response.answerSpans, "periodic_large")
            val single = footer(first).first
            assertTrue(bothHeight > single, "single=$single both=$bothHeight")
            val swapped = response.answerSpans.toMutableList()
            swapped[first.size + 1] = first.first()
            assertTrue(!actual.contentEquals(footer(swapped).second), "Second root is invisible at large font scale")
            val noSet = response.answerSpans.dropLast(1)
            assertTrue(!actual.contentEquals(footer(noSet).second), "The integer set is clipped")
            fun preview(spans: List<TextSpanDto>) = render(null, theme, 640, 1.35f) {
                LiveResultCard(response.copy(answerSpans = spans), null, false, strings, {})
            }
            assertTrue(!preview(noSet).contentEquals(preview(response.answerSpans)), "Preview lost the integer set")
        }
    }

    @Test
    fun overflowCuesTrackOnlyHiddenEdgesAndTheLastTermIsReachable() {
        val state = ScrollState(0)
        val scene = ImageComposeScene(200, 80, Density(1f)) {
            RustMathTheme(ThemeMode.LIGHT) {
                ProvideAppLocale(LocaleDto.AR) {
                    MathScroll(state = state) {
                        Row {
                            Box(Modifier.size(440.dp, 32.dp).background(Color.Black))
                            Box(Modifier.size(60.dp, 32.dp).background(Color.Red))
                        }
                    }
                }
            }
        }
        fun pixels(time: Long) = scene.render(time).use {
            ImageIO.read(ByteArrayInputStream(it.encodeToData()!!.bytes))
        }
        try {
            val start = pixels(0L)
            assertTrue(state.canScrollForward && !state.canScrollBackward)
            state.dispatchRawDelta(state.maxValue.toFloat())
            val end = pixels(30_000_000L)
            assertTrue(state.canScrollBackward && !state.canScrollForward)
            assertTrue(start.getRGB(1, 16) == java.awt.Color.BLACK.rgb)
            assertTrue(end.getRGB(198, 16) == java.awt.Color.RED.rgb)
            assertTrue(start.getRGB(198, 16) != java.awt.Color.BLACK.rgb, "No cue for the next term")
            assertTrue(end.getRGB(1, 16) != java.awt.Color.BLACK.rgb, "No cue for the previous term")
        } finally {
            scene.close()
        }
    }
}
