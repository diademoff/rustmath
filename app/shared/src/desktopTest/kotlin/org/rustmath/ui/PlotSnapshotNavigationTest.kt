package org.rustmath.ui

import androidx.compose.runtime.Composable
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.setValue
import androidx.compose.runtime.snapshots.Snapshot
import androidx.compose.ui.InternalComposeUiApi
import androidx.compose.ui.graphics.Canvas
import androidx.compose.ui.graphics.ImageBitmap
import androidx.compose.ui.input.key.Key
import androidx.compose.ui.input.key.KeyEvent
import androidx.compose.ui.input.key.KeyEventType
import androidx.compose.ui.platform.PlatformContext
import androidx.compose.ui.scene.CanvasLayersComposeScene
import androidx.compose.ui.semantics.SemanticsActions
import androidx.compose.ui.semantics.SemanticsNode
import androidx.compose.ui.semantics.SemanticsOwner
import androidx.compose.ui.semantics.SemanticsProperties
import androidx.compose.ui.semantics.getOrNull
import androidx.compose.ui.unit.Density
import androidx.compose.ui.unit.IntSize
import org.rustmath.model.EndpointDto
import org.rustmath.model.LocaleDto
import org.rustmath.model.PlotDataDto
import org.rustmath.model.PlotIntervalDto
import org.rustmath.model.PlotMarkerDto
import org.rustmath.model.PlotMarkerKindDto
import org.rustmath.model.PlotParamSliderDto
import org.rustmath.model.PlotParamSnapshotDto
import org.rustmath.model.PlotPointDto
import org.rustmath.model.PlotShadedRegionDto
import org.rustmath.model.SignChartDto
import org.rustmath.model.SignIntervalDto
import org.rustmath.model.SolveResponse
import org.rustmath.model.StepCardDto
import org.rustmath.model.VerifySummaryDto
import org.rustmath.ui.i18n.uiStringsFor
import org.rustmath.ui.motion.ProvideFluidMotion
import org.rustmath.ui.plot.InteractivePlotCard
import org.rustmath.ui.screens.NumberLineSignChartView
import org.rustmath.ui.screens.StepsScreen
import org.rustmath.ui.theme.RustMathTheme
import org.rustmath.ui.theme.ThemeMode
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

@OptIn(InternalComposeUiApi::class)
class PlotSnapshotNavigationTest {
    private val slider = PlotParamSliderDto(
        paramName = "a", defaultIndex = 1,
        snapshots = listOf(
            PlotParamSnapshotDto("a = 1", markers = listOf(point(1), point(2))),
            PlotParamSnapshotDto("a = 2"),
            PlotParamSnapshotDto("a = 3", markers = listOf(point(0), point(2))),
        ),
    )
    private val plot = PlotDataDto(title = "y = ax", paramSlider = slider)
    private val en = uiStringsFor(LocaleDto.EN)

    private fun point(index: Int) = PlotMarkerDto(index * 1_000_000L, 0, "P$index", stepIndex = index)

    @Test
    fun unnamedChordEndsLinkToTheSameStepWithDistinctCoordinates() {
        val ends = listOf(-1L, 1L).map { PlotMarkerDto(it, 500_000, stepIndex = 0) }
        val opened = mutableListOf<Int>()
        Scene(locale = LocaleDto.AR) {
            InteractivePlotCard(PlotDataDto(markers = ends), uiStringsFor(LocaleDto.AR), stepCount = 1, onOpenStep = { opened.add(it) })
        }.use { ui ->
            ui.render()
            for (x in listOf("−0.000001", "0.000001")) {
                val label = "\u2066($x, 0.5)\u2069"
                assertTrue(label in ui.description(), ui.description())
                ui.button(label).click()
            }
            assertEquals(listOf(0, 0), opened)
        }
    }

    @Test
    fun arabicExtremumKeepsItsExactCoordinatesInOneLeftToRightRun() {
        val point = PlotMarkerDto(1_000_000, 2_000_000, "صغرى (1, 2)", PlotMarkerKindDto.LOCAL_MIN, 0)
        val data = PlotDataDto(markers = listOf(point))
        Scene(locale = LocaleDto.AR) {
            InteractivePlotCard(data, uiStringsFor(LocaleDto.AR), stepCount = 1, onOpenStep = {})
        }.use { ui ->
            ui.render()
            val label = "صغرى \u2066(1, 2)\u2069"
            assertEquals(label, ui.description())
            ui.button(label).click()
        }
    }

    @Test
    fun buttonsAndFocusedArrowKeysMoveTheViewportAlongPhysicalAxesInBothDirections() {
        for (locale in listOf(LocaleDto.AR, LocaleDto.EN)) {
            val strings = uiStringsFor(locale)
            Scene(locale = locale) { InteractivePlotCard(plot, strings) }.use { ui ->
                ui.render()
                ui.button(strings.plotZoomIn).click()
                ui.render()
                val initial = ui.graphBounds()
                ui.button(strings.plotPanRight).click()
                ui.render()
                assertTrue("x: −2.4 … 7.2" in ui.graphBounds(), ui.graphBounds())
                assertTrue(ui.graph()[SemanticsActions.RequestFocus].action!!.invoke())
                ui.render()
                ui.press(Key.DirectionLeft)
                assertEquals(initial, ui.graphBounds())
                ui.press(Key.DirectionUp)
                assertTrue("y: −2.4 … 7.2" in ui.graphBounds(), ui.graphBounds())
                ui.button(strings.plotPanDown).click()
                ui.render()
                assertEquals(initial, ui.graphBounds())
            }
        }
    }

    @Test
    fun graphDescriptionFollowsTheSnapshotAndIncludesPointsWithoutStepLinks() {
        val unlinked = PlotMarkerDto(-1, 500_000, "Q", open = true)
        val shade = PlotShadedRegionDto(listOf(PlotPointDto(), PlotPointDto(2_000_000), PlotPointDto(2_000_000, 1_000_000)))
        val other = slider.snapshots[1].copy(markers = listOf(unlinked), shaded = listOf(shade))
        val data = plot.copy(
            intervals = listOf(PlotIntervalDto(rightMicros = 250_000)),
            paramSlider = slider.copy(snapshots = listOf(slider.snapshots[0], other)),
        )
        for (locale in LocaleDto.entries) {
            val strings = uiStringsFor(locale)
            Scene(locale = locale) { InteractivePlotCard(data, strings) }.use { ui ->
                ui.render()
                val info = ui.description()
                assertTrue("\u2066Q (−0.000001, 0.5)\u2069" in info && strings.pointExcluded in info, info)
                assertTrue(strings.plotIntervals in info && "−∞ … 0.25" in info, info)
                assertTrue(strings.plotShading in info && "x: 0 … 2" in info, info)
                ui.button("a = 1").click()
                ui.render()
                assertTrue("P1" in ui.description() && "Q (" !in ui.description())
            }
        }
    }

    @Test
    fun signTableAnnouncesMembershipSeparatelyFromTheSign() {
        for (locale in listOf(LocaleDto.RU, LocaleDto.AR)) {
            val strings = uiStringsFor(locale)
            var selected by mutableStateOf(false)
            Scene(locale = locale) {
                val interval = SignIntervalDto(EndpointDto.NegInf, EndpointDto.PosInf, selected = selected)
                NumberLineSignChartView(SignChartDto("x", intervals = listOf(interval)), strings)
            }.use { ui ->
                for (value in listOf(false, true)) {
                    selected = value
                    ui.render()
                    val expected = if (value) strings.intervalIncluded else strings.intervalExcluded
                    assertTrue(ui.nodes.any { it.config.getOrNull(SemanticsProperties.StateDescription) == expected })
                }
            }
        }
    }

    private fun Scene.graph() = nodes.single {
        it.config.getOrNull(SemanticsProperties.StateDescription)?.contains("x: ") == true
    }.config

    private fun Scene.description() = graph()[SemanticsProperties.ContentDescription].single()
    private fun Scene.graphBounds() = graph()[SemanticsProperties.StateDescription]

    @Test
    fun stepChoosesItsSnapshotAndSharedStepKeepsTheCurrentOne() {
        var active by mutableStateOf(1)
        val opened = mutableListOf<Int>()
        Scene {
            InteractivePlotCard(plot, en, activeStep = active, stepCount = 3, onOpenStep = { opened.add(it) })
        }.use { ui ->
            ui.expectSnapshot(0)
            ui.button("P1").click()
            assertEquals(listOf(1), opened)
            active = 0
            ui.expectSnapshot(2)
            active = 2
            ui.expectSnapshot(2)
            ui.button("P2").click()
            assertEquals(listOf(1, 2), opened)
        }
    }

    @Test
    fun manualChoiceSurvivesRecompositionAndResetUsesTheNonzeroDefault() {
        var locale by mutableStateOf(LocaleDto.EN)
        Scene {
            InteractivePlotCard(plot, uiStringsFor(locale), activeStep = 0, stepCount = 3, onOpenStep = {})
        }.use { ui ->
            ui.expectSnapshot(2)
            ui.button("a = 1").click()
            ui.expectSnapshot(0)
            locale = LocaleDto.RU
            ui.expectSnapshot(0)
            ui.button(uiStringsFor(locale).plotReset).click()
            ui.expectSnapshot(slider.defaultIndex)
        }
    }

    @Test
    fun localizedControlsHaveTouchTargetsAndSliderAnnouncesTheSelectedParameter() {
        for ((theme, locale) in listOf(ThemeMode.LIGHT to LocaleDto.RU, ThemeMode.DARK to LocaleDto.AR)) {
            val strings = uiStringsFor(locale)
            var collapsed = false
            Scene(theme, locale, density = 2f) {
                InteractivePlotCard(plot, strings, onCollapse = { collapsed = true })
            }.use { ui ->
                ui.expectSnapshot(slider.defaultIndex, checkDescription = true)
                val controls = listOf(strings.plotZoomIn, strings.plotZoomOut, strings.plotReset, strings.hideGraph)
                for (label in controls + slider.snapshots.map { it.paramValueLabel }) {
                    val bounds = ui.button(label).touchBoundsInRoot
                    val minPx = 48f * ui.density
                    assertTrue(bounds.width >= minPx && bounds.height >= minPx, "$locale: $label $bounds at 2x")
                }
                assertTrue(ui.sliderNode().config[SemanticsActions.SetProgress].action!!.invoke(2f))
                ui.expectSnapshot(2, checkDescription = true)
                ui.button(strings.hideGraph).click()
                assertTrue(collapsed)
            }
        }
    }

    @Test
    fun sharedStepRoundTripRetainsZoomAndSnapshotUntilResponseChanges() {
        val steps = List(24) { i ->
            StepCardDto(index = i, before = "x + $i", after = "x", verified = true, confidence = "proved")
        }
        val shared = slider.snapshots.map { it.copy(markers = listOf(point(2))) }
        var response by mutableStateOf(SolveResponse(
            ok = true, verified = true, verify = VerifySummaryDto(passed = true, stepCount = steps.size),
            problem = "y = ax", answer = "x", steps = steps, plot = plot.copy(paramSlider = slider.copy(snapshots = shared)),
        ))
        Scene(height = 640) {
            StepsScreen(response, 0, en, onSelectMethod = {}, onCopySolution = {}, onBack = {})
        }.use { ui ->
            ui.render()
            ui.showGraph()
            ui.expectSnapshot(slider.defaultIndex)
            val initial = ui.graphBounds()
            ui.button("a = 3").click()
            ui.button(en.plotZoomIn).click()
            ui.button(en.plotPanRight).click()
            ui.expectSnapshot(2)
            val zoomed = ui.graphBounds()
            assertTrue(initial != zoomed)
            ui.button("P2").click()
            ui.render()
            assertTrue(ui.nodes.none { SemanticsActions.SetProgress in it.config })
            ui.showGraph()
            ui.expectSnapshot(2)
            assertEquals(zoomed, ui.graphBounds())
            response = response.copy(answer = "2x")
            ui.expectSnapshot(slider.defaultIndex)
            assertEquals(initial, ui.graphBounds())
        }
    }

    @Test
    fun verifiedSnapshotLinkChangesTheStepUsedWhenReopeningThePlot() {
        val steps = List(3) { i ->
            StepCardDto(index = i, before = "x + $i", after = "x", verified = true, confidence = "proved")
        }
        val response = SolveResponse(
            ok = true, verified = true, verify = VerifySummaryDto(passed = true, stepCount = steps.size),
            problem = "y = ax", answer = "x", steps = steps, plot = plot,
        )
        Scene(height = 1800) {
            StepsScreen(response, 0, en, onSelectMethod = {}, onCopySolution = {}, onBack = {})
        }.use { ui ->
            ui.expectSnapshot(2)
            ui.button("a = 1").click()
            ui.expectSnapshot(0)
            ui.button("P1").click()
            ui.render()
            ui.button(en.hideGraph).click()
            ui.render()
            // The collapsed plot has a text button; the app bar also has a graph icon.
            val reopen = ui.nodes.filter { it.clickable && it.hasText(en.jumpToGraph) }
            assertEquals(1, reopen.size, "Collapsed card: ${ui.buttons()}")
            reopen.single().click()
            ui.expectSnapshot(0)
        }
    }

    private fun Scene.showGraph() = nodes.filter {
        it.clickable && en.jumpToGraph in it.config.getOrNull(SemanticsProperties.ContentDescription).orEmpty()
    }.minBy { it.boundsInRoot.top }.click()

    private fun Scene.expectSnapshot(index: Int, checkDescription: Boolean = false) {
        render()
        val config = sliderNode().config
        assertEquals(index.toFloat(), config[SemanticsProperties.ProgressBarRangeInfo].current)
        if (checkDescription) {
            val label = slider.snapshots[index].paramValueLabel
            val descriptions = config.getOrNull(SemanticsProperties.ContentDescription).orEmpty() +
                config.getOrNull(SemanticsProperties.StateDescription).orEmpty()
            assertTrue(descriptions.any { label in it }, "Expected $label in slider semantics: $descriptions")
        }
        slider.snapshots.forEachIndexed { i, snapshot ->
            val chip = button(snapshot.paramValueLabel)
            assertEquals(i == index, chip.config.getOrNull(SemanticsProperties.Selected), snapshot.paramValueLabel)
        }
    }

    private fun Scene.sliderNode(): SemanticsNode {
        val sliders = nodes.filter { SemanticsActions.SetProgress in it.config }
        assertEquals(1, sliders.size, "Slider missing: ${buttons()}")
        return sliders.single()
    }

    private fun Scene.buttons() = nodes.filter { it.clickable }.map {
        it.config.getOrNull(SemanticsProperties.Text) to it.config.getOrNull(SemanticsProperties.ContentDescription)
    }

    private fun Scene.button(label: String): SemanticsNode {
        val matches = nodes.filter { node ->
            node.clickable && (node.hasText(label) || label in node.config.getOrNull(SemanticsProperties.ContentDescription).orEmpty())
        }
        assertEquals(1, matches.size, "Expected one clickable '$label'")
        return matches.single()
    }

    private val SemanticsNode.clickable get() = SemanticsActions.OnClick in config
    private fun SemanticsNode.hasText(label: String) = config.getOrNull(SemanticsProperties.Text).orEmpty().any { it.text == label }
    private fun SemanticsNode.click() = assertTrue(config[SemanticsActions.OnClick].action!!.invoke())

    private class Scene(
        theme: ThemeMode = ThemeMode.LIGHT,
        locale: LocaleDto = LocaleDto.EN,
        val density: Float = 1f,
        height: Int = 900,
        content: @Composable () -> Unit,
    ) : AutoCloseable {
        private lateinit var owner: SemanticsOwner
        private val platform = object : PlatformContext by PlatformContext.Empty {
            override val semanticsOwnerListener = object : PlatformContext.SemanticsOwnerListener {
                override fun onSemanticsOwnerAppended(semanticsOwner: SemanticsOwner) { owner = semanticsOwner }
                override fun onSemanticsOwnerRemoved(semanticsOwner: SemanticsOwner) = Unit
                override fun onSemanticsChange(semanticsOwner: SemanticsOwner) = Unit
                override fun onLayoutChange(semanticsOwner: SemanticsOwner, semanticsNodeId: Int) = Unit
            }
        }
        private val size = IntSize((420 * density).toInt(), (height * density).toInt())
        private val canvas = Canvas(ImageBitmap(size.width, size.height))
        private val scene = CanvasLayersComposeScene(size = size, density = Density(density), platformContext = platform)
        private var nanos = 0L

        init {
            scene.setContent {
                RustMathTheme(theme) {
                    ProvideAppLocale(locale) { ProvideFluidMotion(userMotionScale = 0f, content = content) }
                }
            }
        }

        val nodes get() = descendants(owner.rootSemanticsNode)
        private fun descendants(node: SemanticsNode): List<SemanticsNode> = listOf(node) + node.children.flatMap(::descendants)

        fun press(key: Key) {
            scene.sendKeyEvent(KeyEvent(key = key, type = KeyEventType.KeyDown))
            scene.sendKeyEvent(KeyEvent(key = key, type = KeyEventType.KeyUp))
            render()
        }

        fun render() {
            repeat(3) {
                Snapshot.sendApplyNotifications()
                nanos += 16_000_000L
                scene.render(canvas, nanos)
            }
        }

        override fun close() = scene.close()
    }
}
