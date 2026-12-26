package org.rustmath.ui

import androidx.compose.foundation.layout.Box
import androidx.compose.material3.lightColorScheme
import androidx.compose.runtime.CompositionLocalProvider
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.setValue
import androidx.compose.ui.ImageComposeScene
import androidx.compose.ui.Modifier
import androidx.compose.ui.geometry.Offset
import androidx.compose.ui.geometry.Rect
import androidx.compose.ui.geometry.Size
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.input.pointer.PointerEventType
import androidx.compose.ui.layout.onGloballyPositioned
import androidx.compose.ui.unit.Density
import androidx.compose.ui.unit.IntSize
import org.rustmath.model.AtomKindDto
import org.rustmath.model.CriticalPointDto
import org.rustmath.model.DisplayNodeDto
import org.rustmath.model.DisplayNodeKindDto
import org.rustmath.model.LocaleDto
import org.rustmath.model.SignChartDto
import org.rustmath.ui.i18n.uiStringsFor
import org.rustmath.ui.motion.LocalMotionScale
import org.rustmath.ui.plot.PlotPalette
import org.rustmath.ui.plot.PlotViewport
import org.rustmath.ui.plot.formatTick
import org.rustmath.ui.plot.gridTicks
import org.rustmath.ui.plot.markerLabelBounds
import org.rustmath.ui.plot.niceGridStep
import org.rustmath.ui.plot.plotLabelBounds
import org.rustmath.ui.screens.NumberLineSignChartView
import org.rustmath.ui.theme.RustMathTheme
import org.rustmath.ui.theme.ThemeMode
import org.rustmath.ui.theme.wcagContrastRatio
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class SchoolPlotInteractionTest {
    @Test
    fun graphLabelsAndCurvesRemainReadableWithLowContrastDynamicColors() {
        val scheme = lightColorScheme(
            surface = Color.White, surfaceContainerHigh = Color.White,
            onSurface = Color.White, onSurfaceVariant = Color.White,
            primary = Color.White, tertiary = Color.White,
        )
        val colors = PlotPalette.fromColorScheme(scheme)
        assertTrue(wcagContrastRatio(colors.tickLabel, scheme.surface) >= 4.5f)
        assertTrue(wcagContrastRatio(colors.labelText, colors.labelBg) >= 4.5f)
        for (color in listOf(colors.primaryCurve, colors.secondaryCurve, colors.axis)) {
            assertTrue(wcagContrastRatio(color, scheme.surface) >= 3f)
        }
    }

    @Test
    fun labelsFitTheActualFontAndLeaveSpaceForPreviouslyPlacedAxes() {
        val canvas = Size(160f, 90f)
        val large = Rect(110f, 85f, 205f, 116f)
        val placed = Rect(61f, 55f, 156f, 86f)
        assertEquals(placed, plotLabelBounds(large, canvas, 4f, emptyList()))
        assertNull(plotLabelBounds(large, Size(95f, 80f), 4f, emptyList()))
        assertNull(plotLabelBounds(Rect(4f, 56f, 60f, 76f), canvas, 4f, listOf(placed)))
        val left = Rect(4f, 56f, 57f, 76f)
        assertEquals(left, plotLabelBounds(left, canvas, 4f, listOf(placed)))
    }

    @Test
    fun nearbyRootsKeepBothLabelsClearOfEachOtherAndThePoints() {
        val canvas = Size(240f, 248f)
        val points = listOf(Offset(110f, 124f), Offset(130f, 124f))
        for (pill in listOf(Size(40f, 18f), Size(105f, 34f))) {
            val occupied = points.map { Rect(it, 12f) }.toMutableList()
            for (point in points) {
                val label = assertNotNull(markerLabelBounds(point, pill, canvas, 4f, occupied))
                assertTrue(occupied.none { label.overlaps(it) })
                assertTrue(label.left >= 4f && label.right <= canvas.width - 4f)
                occupied.add(label)
            }
        }
        assertNull(markerLabelBounds(points.first(), Size(250f, 20f), canvas, 4f, emptyList()))
    }

    @Test
    fun tightZoomKeepsAdjacentTicksDistinctOnBothSidesOfZero() {
        val ticks = gridTicks(-0.01f, 0.01f, niceGridStep(0.02f))
        val labels = ticks.map(::formatTick)
        assertTrue(labels.size > 2)
        assertEquals(labels.size, labels.toSet().size, labels.toString())
        assertEquals("−0.005", formatTick(-0.005f))
        assertEquals("0", formatTick(-0f))
    }

    @Test
    fun equalAspectZoomKeepsThePointUnderTheFingerEvenOutsideTheOriginalSquare() {
        val view = PlotViewport(-1f, 1f, -1f, 1f, true)
        for ((w, h) in listOf(720f to 240f, 240f to 720f)) {
            for (factor in listOf(0.5f, 2f)) {
                for (focus in listOf(Offset(12f, 18f), Offset(w - 12f, h - 18f))) {
                    val (x, y) = view.screenToWorld(focus.x, focus.y, w, h)
                    val zoomed = view.zoom(factor, focus.x, focus.y, w, h)
                    val mapped = zoomed.worldToScreen(x, y, w, h)
                    assertTrue((focus - mapped).getDistance() < 0.01f, "$focus moved to $mapped")
                }
            }
        }
    }

    @Test
    fun simultaneousPinchAndPanMoveTheAnchorByExactlyTheCentroidDelta() {
        val focus = Offset(104f, 68f)
        val pan = Offset(20f, -11f)
        for (equalAspect in listOf(true, false)) {
            val view = PlotViewport(-1f, 1f, -1f, 1f, equalAspect)
            val (x, y) = view.screenToWorld(focus.x, focus.y, 720f, 240f)
            val after = view.transform(focus, pan, 2f, IntSize(720, 240))
            val mapped = after.worldToScreen(x, y, 720f, 240f)
            assertTrue((focus + pan - mapped).getDistance() < 0.01f, "$focus moved to $mapped")
            assertEquals(view, view.transform(Offset.Unspecified, Offset.Zero, 2f, IntSize(720, 240)))
            assertEquals(view, view.transform(focus, pan, 2f, IntSize.Zero))
        }
    }

    @Test
    fun numberLineInspectsTheTappedPointAndClearsItWhenTheProblemChanges() {
        for (locale in listOf(LocaleDto.AR, LocaleDto.EN)) {
            for (mode in listOf(ThemeMode.DARK, ThemeMode.LIGHT)) {
                checkInspection(locale, mode, if (locale == LocaleDto.AR) 320 else 720)
            }
        }
    }

    private fun checkInspection(locale: LocaleDto, mode: ThemeMode, width: Int) {
        fun number(n: String) = DisplayNodeDto(DisplayNodeKindDto.Atom(AtomKindDto.NUMBER, n))
        var chart by mutableStateOf(
            SignChartDto(
                variable = "x",
                points = listOf(
                    CriticalPointDto(number("-1"), isPole = true),
                    CriticalPointDto(number("2"), included = true, multiplicity = 2),
                ),
            ),
        )
        var height = 0
        val scene = ImageComposeScene(width, 420, Density(1f)) {
            RustMathTheme(themeMode = mode) {
                ProvideAppLocale(locale) {
                    CompositionLocalProvider(LocalMotionScale provides 0f) {
                        Box(Modifier.onGloballyPositioned { height = it.size.height }) {
                            NumberLineSignChartView(chart, uiStringsFor(locale))
                        }
                    }
                }
            }
        }
        try {
            scene.render()
            val initial = height
            fun tap(point: Int, time: Long) {
                val at = Offset(10f + (width - 44f) * point / 3, 42f)
                scene.sendPointerEvent(PointerEventType.Press, position = at, timeMillis = time)
                scene.sendPointerEvent(PointerEventType.Release, position = at, timeMillis = time + 20)
                scene.render()
            }
            tap(1, 100)
            assertTrue(height > initial, "No pole explanation in $locale $mode")
            tap(1, 600)
            assertEquals(initial, height, "Tapping the same point should close its explanation")
            tap(2, 1100)
            assertTrue(height > initial, "No included endpoint explanation")
            chart = chart.copy(variable = "t")
            scene.render()
            assertEquals(initial, height, "Old selection leaked into a different chart")
        } finally {
            scene.close()
        }
    }
}
