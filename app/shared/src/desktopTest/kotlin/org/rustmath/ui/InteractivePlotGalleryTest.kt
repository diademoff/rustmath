package org.rustmath.ui

import androidx.compose.foundation.background
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.width
import androidx.compose.ui.ImageComposeScene
import androidx.compose.ui.Modifier
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.layout.onGloballyPositioned
import androidx.compose.ui.unit.Density
import androidx.compose.ui.unit.IntSize
import androidx.compose.ui.unit.dp
import org.rustmath.bridge.NativeSolverClient
import org.rustmath.model.LocaleDto
import org.rustmath.model.PLOT_MICRO_SCALE
import org.rustmath.model.PlotCircleDto
import org.rustmath.model.PlotDataDto
import org.rustmath.model.PlotKindDto
import org.rustmath.model.PlotMarkerDto
import org.rustmath.model.PlotMarkerKindDto
import org.rustmath.model.PlotPointDto
import org.rustmath.model.PlotSegmentDto
import org.rustmath.model.PlotShadedRegionDto
import org.rustmath.model.PlotStrokeDto
import org.rustmath.model.PlotVectorDto
import org.rustmath.model.SolveRequest
import org.rustmath.model.SolveResponse
import org.rustmath.model.SolverJson
import org.rustmath.ui.i18n.uiStringsFor
import org.rustmath.ui.plot.InteractivePlotCard
import org.rustmath.ui.plot.PlotViewport
import org.rustmath.ui.plot.formatTick
import org.rustmath.ui.plot.gridTicks
import org.rustmath.ui.plot.niceGridStep
import org.rustmath.ui.screens.StepsScreen
import org.rustmath.ui.theme.RustMathTheme
import org.rustmath.ui.theme.ThemeMode
import kotlin.math.abs
import kotlin.math.cos
import kotlin.math.roundToLong
import kotlin.math.sin
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

/**
 * Unit and headless Skia gallery tests for the interactive 2D Canvas plotter
 * covering Function, Conic, DefiniteArea, and Argand visualizations in Light/Dark & EN/RU.
 */
class InteractivePlotGalleryTest {
    private fun micros(value: Double): Long = (value * PLOT_MICRO_SCALE).roundToLong()

    private fun pt(x: Double, y: Double): PlotPointDto = PlotPointDto(micros(x), micros(y))

    private fun renderPlot(plot: PlotDataDto, theme: ThemeMode, locale: LocaleDto): ByteArray {
        var measured = IntSize.Zero
        val scene = ImageComposeScene(width = 900, height = 680, density = Density(2f)) {
            RustMathTheme(themeMode = theme) {
                Box(
                    modifier = Modifier
                        .background(if (theme == ThemeMode.DARK) Color(0xFF121212) else Color.White)
                        .padding(16.dp)
                        .width(400.dp)
                        .onGloballyPositioned { measured = it.size },
                ) {
                    InteractivePlotCard(plot = plot, strings = uiStringsFor(locale))
                }
            }
        }
        val bytes = try {
            val image = scene.render(nanoTime = 0L)
            assertTrue(image.width > 0 && image.height > 0, "Plot Skia image failed")
            image.encodeToData()?.bytes ?: ByteArray(0)
        } finally {
            scene.close()
        }
        assertTrue(measured.width > 0 && measured.height > 0, "Plot card did not lay out")
        assertTrue(bytes.size > 2_000, "Rendered plot PNG unexpectedly tiny (${bytes.size} bytes)")
        return bytes
    }

    @Test
    fun viewportGeometryZoomPanAndEqualAspectHold() {
        val vp = PlotViewport(-4f, 4f, -4f, 4f, equalAspect = true)
        val pxX = vp.pixelsPerWorldX(800f, 400f)
        val pxY = vp.pixelsPerWorldY(800f, 400f)
        assertTrue(abs(pxX - pxY) < 1e-3f, "equalAspect must enforce 1:1 world scale: $pxX vs $pxY")

        val screen = vp.worldToScreen(2f, -1f, 800f, 400f)
        val (wx, wy) = vp.screenToWorld(screen.x, screen.y, 800f, 400f)
        assertTrue(abs(wx - 2f) < 1e-3f && abs(wy + 1f) < 1e-3f, "Round-trip failed: ($wx, $wy)")

        val panned = vp.pan(dxPx = 50f, dyPx = -25f, width = 800f, height = 400f)
        assertTrue(panned.xMin < vp.xMin, "Dragging right must shift viewport left")
        assertTrue(panned.yMin < vp.yMin, "Dragging up must shift viewport down")

        val focusScreen = vp.worldToScreen(1f, 1f, 800f, 400f)
        val zoomed = vp.zoom(0.5f, focusScreen.x, focusScreen.y, 800f, 400f)
        assertTrue(abs(zoomed.xSpan - vp.xSpan * 0.5f) < 1e-3f, "Zoom 0.5 should halve xSpan")
        val (afterX, afterY) = zoomed.screenToWorld(focusScreen.x, focusScreen.y, 800f, 400f)
        assertTrue(abs(afterX - 1f) < 1e-2f && abs(afterY - 1f) < 1e-2f, "Zoom focus drifted: ($afterX, $afterY)")

        assertEquals(2f, niceGridStep(12f, targetTicks = 6))
        assertEquals(listOf(-2f, 0f, 2f), gridTicks(-2.5f, 2.5f, 2f))
        assertEquals("0", formatTick(0f))
        assertEquals("\u22123", formatTick(-3f))
        assertEquals("1.5", formatTick(1.5f))
    }

    @Test
    fun solverResponsePlotDtoRoundTripsAndStaysBackwardCompatible() {
        val legacyJson = """{"ok":true,"problem":"2+2","method_id":"eval","answer":"4"}"""
        val legacy = SolverJson.codec.decodeFromString<SolveResponse>(legacyJson)
        assertNull(legacy.plot)

        val plot = sampleArgandPlot(LocaleDto.EN)
        val wrapped = SolveResponse(ok = true, problem = "1 + i", methodId = "complex_polar", answer = "sqrt(2) cis(pi/4)", plot = plot)
        val encoded = SolverJson.codec.encodeToString(SolveResponse.serializer(), wrapped)
        val decoded = SolverJson.codec.decodeFromString<SolveResponse>(encoded)
        assertNotNull(decoded.plot)
        assertEquals(plot, decoded.plot)
    }

    @Test
    fun skiaGalleryRendersAllFourPlotTypesAcrossThemesAndLocales() {
        val gallery = listOf(
            sampleFunctionPlot(LocaleDto.EN) to LocaleDto.EN,
            sampleFunctionPlot(LocaleDto.RU) to LocaleDto.RU,
            sampleConicPlot(LocaleDto.EN) to LocaleDto.EN,
            sampleConicPlot(LocaleDto.RU) to LocaleDto.RU,
            sampleDefiniteAreaPlot(LocaleDto.EN) to LocaleDto.EN,
            sampleDefiniteAreaPlot(LocaleDto.RU) to LocaleDto.RU,
            sampleArgandPlot(LocaleDto.EN) to LocaleDto.EN,
            sampleArgandPlot(LocaleDto.RU) to LocaleDto.RU,
        )
        for ((plot, locale) in gallery) {
            val lightPng = renderPlot(plot, ThemeMode.LIGHT, locale)
            val darkPng = renderPlot(plot, ThemeMode.DARK, locale)
            assertTrue(!lightPng.contentEquals(darkPng), "Light and dark renders must differ for ${plot.kind}")
        }
    }

    @Test
    fun stepsScreenRendersAttachedPlotCardCleanly() {
        val response = SolveResponse(
            ok = true,
            problem = "x^2 - 1",
            methodId = "func_analyze",
            methodLabel = "Function analysis",
            answer = "Domain: R",
            plot = sampleFunctionPlot(LocaleDto.RU),
        )
        val scene = ImageComposeScene(width = 900, height = 1400, density = Density(2f)) {
            RustMathTheme(themeMode = ThemeMode.LIGHT) {
                StepsScreen(
                    response = response,
                    selectedMethodIndex = 0,
                    strings = uiStringsFor(LocaleDto.RU),
                    onSelectMethod = {},
                    onCopySolution = {},
                    onBack = {},
                )
            }
        }
        val bytes = try {
            scene.render(nanoTime = 0L).encodeToData()?.bytes ?: ByteArray(0)
        } finally {
            scene.close()
        }
        assertTrue(bytes.size > 4_000, "StepsScreen with attached plot PNG unexpectedly small")
    }

    @Test
    fun endToEndNativeRustPlotsDeserializeAndRenderAllFourKinds() {
        val requests = listOf(
            PlotKindDto.FUNCTION to SolveRequest(
                protocolInput = "{frac({1},{x-1})}",
                analysisMode = "function",
                locale = LocaleDto.EN,
            ),
            PlotKindDto.CONIC to SolveRequest(
                protocolInput = "{frac({x^2},{4})-frac({y^2},{9})=1}",
                analysisMode = "conic",
                locale = LocaleDto.RU,
            ),
            PlotKindDto.DEFINITE_AREA to SolveRequest(
                protocolInput = "{integral_def({-1},{2},{x},{x})}",
                areaMode = true,
                locale = LocaleDto.EN,
            ),
            PlotKindDto.ARGAND to SolveRequest(
                protocolInput = "{1+imag({})}",
                analysisMode = "polar",
                allowComplex = true,
                locale = LocaleDto.RU,
            ),
        )
        for ((expectedKind, req) in requests) {
            val response = NativeSolverClient.solve(req)
            assertTrue(response.ok, "Native solve failed for $expectedKind: ${response.error}")
            val plot = assertNotNull(response.plot, "Expected PlotDataDto for $expectedKind")
            assertEquals(expectedKind, plot.kind)
            val png = renderPlot(plot, ThemeMode.LIGHT, req.locale)
            assertTrue(png.size > 2_000, "Native plot Skia PNG too small for $expectedKind")
        }
    }

    private fun sampleFunctionPlot(locale: LocaleDto): PlotDataDto {
        val leftBranch = (-40..-3).map { i -> val x = i / 10.0; pt(x, 1.0 / x + x * 0.25) }
        val rightBranch = (3..40).map { i -> val x = i / 10.0; pt(x, 1.0 / x + x * 0.25) }
        return PlotDataDto(
            kind = PlotKindDto.FUNCTION,
            title = if (locale == LocaleDto.RU) "График функции" else "Function graph",
            xLabel = "x",
            yLabel = "y",
            xMinMicros = micros(-4.5),
            xMaxMicros = micros(4.5),
            yMinMicros = micros(-4.5),
            yMaxMicros = micros(4.5),
            equalAspect = false,
            segments = listOf(
                PlotSegmentDto(points = leftBranch, style = PlotStrokeDto.PRIMARY),
                PlotSegmentDto(points = rightBranch, style = PlotStrokeDto.PRIMARY),
                PlotSegmentDto(points = listOf(pt(0.0, -4.5), pt(0.0, 4.5)), style = PlotStrokeDto.ASYMPTOTE),
            ),
            markers = listOf(
                PlotMarkerDto(micros(2.0), micros(1.0), "min (2, 1)", PlotMarkerKindDto.LOCAL_MIN),
                PlotMarkerDto(micros(-2.0), micros(-1.0), "max (-2, -1)", PlotMarkerKindDto.LOCAL_MAX),
            ),
        )
    }

    private fun sampleConicPlot(locale: LocaleDto): PlotDataDto {
        val rightBranch = (-12..12).map { i -> val t = i / 8.0; pt(2.0 * kotlin.math.cosh(t), 1.5 * kotlin.math.sinh(t)) }
        val leftBranch = (-12..12).map { i -> val t = i / 8.0; pt(-2.0 * kotlin.math.cosh(t), 1.5 * kotlin.math.sinh(t)) }
        return PlotDataDto(
            kind = PlotKindDto.CONIC,
            title = if (locale == LocaleDto.RU) "Гипербола" else "Hyperbola",
            xLabel = "x",
            yLabel = "y",
            xMinMicros = micros(-6.0),
            xMaxMicros = micros(6.0),
            yMinMicros = micros(-5.0),
            yMaxMicros = micros(5.0),
            equalAspect = true,
            segments = listOf(
                PlotSegmentDto(points = rightBranch, style = PlotStrokeDto.PRIMARY),
                PlotSegmentDto(points = leftBranch, style = PlotStrokeDto.PRIMARY),
                PlotSegmentDto(points = listOf(pt(-6.0, -4.5), pt(6.0, 4.5)), style = PlotStrokeDto.ASYMPTOTE),
                PlotSegmentDto(points = listOf(pt(-6.0, 4.5), pt(6.0, -4.5)), style = PlotStrokeDto.ASYMPTOTE),
            ),
            circles = listOf(PlotCircleDto(0L, 0L, micros(2.0), PlotStrokeDto.GUIDE)),
            markers = listOf(
                PlotMarkerDto(0L, 0L, "O(0, 0)", PlotMarkerKindDto.CENTER),
                PlotMarkerDto(micros(2.5), 0L, "F1", PlotMarkerKindDto.FOCUS),
                PlotMarkerDto(micros(-2.5), 0L, "F2", PlotMarkerKindDto.FOCUS),
                PlotMarkerDto(micros(2.0), 0L, "V1", PlotMarkerKindDto.VERTEX),
            ),
        )
    }

    private fun sampleDefiniteAreaPlot(locale: LocaleDto): PlotDataDto {
        val curve = (-15..25).map { i -> val x = i / 10.0; pt(x, x * x - 1.0) }
        val negPoly = buildList {
            add(pt(-1.0, 0.0))
            (-10..10).forEach { i -> val x = i / 10.0; add(pt(x, x * x - 1.0)) }
            add(pt(1.0, 0.0))
        }
        val posPoly = buildList {
            add(pt(1.0, 0.0))
            (10..20).forEach { i -> val x = i / 10.0; add(pt(x, x * x - 1.0)) }
            add(pt(2.0, 0.0))
        }
        return PlotDataDto(
            kind = PlotKindDto.DEFINITE_AREA,
            title = if (locale == LocaleDto.RU) "Определённый интеграл" else "Definite integral",
            xLabel = "x",
            yLabel = "y",
            xMinMicros = micros(-1.8),
            xMaxMicros = micros(2.6),
            yMinMicros = micros(-1.5),
            yMaxMicros = micros(3.6),
            equalAspect = false,
            segments = listOf(PlotSegmentDto(points = curve, style = PlotStrokeDto.PRIMARY)),
            shaded = listOf(
                PlotShadedRegionDto(polygon = negPoly, positive = false),
                PlotShadedRegionDto(polygon = posPoly, positive = true),
            ),
            markers = listOf(
                PlotMarkerDto(micros(-1.0), 0L, "x = -1", PlotMarkerKindDto.SPLIT_ZERO),
                PlotMarkerDto(micros(1.0), 0L, "x = 1", PlotMarkerKindDto.SPLIT_ZERO),
                PlotMarkerDto(micros(2.0), 0L, "x = 2", PlotMarkerKindDto.SPLIT_ZERO),
            ),
        )
    }

    private fun sampleArgandPlot(locale: LocaleDto): PlotDataDto {
        val radius = 2.0
        val roots = (0..2).map { k ->
            val theta = k * (2.0 * Math.PI / 3.0) + Math.PI / 6.0
            PlotMarkerDto(micros(radius * cos(theta)), micros(radius * sin(theta)), "z${k + 1}", PlotMarkerKindDto.COMPLEX_ROOT)
        }
        return PlotDataDto(
            kind = PlotKindDto.ARGAND,
            title = if (locale == LocaleDto.RU) "Комплексная плоскость" else "Argand plane",
            xLabel = "Re",
            yLabel = "Im",
            xMinMicros = micros(-3.0),
            xMaxMicros = micros(3.0),
            yMinMicros = micros(-3.0),
            yMaxMicros = micros(3.0),
            equalAspect = true,
            circles = listOf(PlotCircleDto(0L, 0L, micros(radius), PlotStrokeDto.GUIDE)),
            vectors = listOf(
                PlotVectorDto(micros(1.732), micros(1.0), "z = √3 + i", primary = true, angleMdeg = 30_000L),
            ),
            markers = roots,
        )
    }
}
