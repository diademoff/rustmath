package org.rustmath.ui.plot

import androidx.compose.foundation.background
import androidx.compose.foundation.border
import androidx.compose.foundation.clickable
import androidx.compose.foundation.focusable
import androidx.compose.foundation.gestures.detectTapGestures
import androidx.compose.foundation.gestures.detectTransformGestures
import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.ExperimentalLayoutApi
import androidx.compose.foundation.layout.FlowRow
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.height
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.sizeIn
import androidx.compose.foundation.shape.RoundedCornerShape
import androidx.compose.material3.Icon
import androidx.compose.material3.IconButton
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Surface
import androidx.compose.material3.Text
import androidx.compose.material3.TextButton
import androidx.compose.runtime.Composable
import androidx.compose.runtime.LaunchedEffect
import androidx.compose.runtime.MutableState
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableIntStateOf
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.remember
import androidx.compose.runtime.rememberUpdatedState
import androidx.compose.runtime.setValue
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.draw.clip
import androidx.compose.ui.draw.drawWithCache
import androidx.compose.ui.focus.onFocusChanged
import androidx.compose.ui.graphics.drawscope.clipRect
import androidx.compose.ui.input.key.Key
import androidx.compose.ui.input.key.KeyEventType
import androidx.compose.ui.input.key.key
import androidx.compose.ui.input.key.onKeyEvent
import androidx.compose.ui.input.key.type
import androidx.compose.ui.input.pointer.pointerInput
import androidx.compose.ui.layout.onSizeChanged
import androidx.compose.ui.semantics.Role
import androidx.compose.ui.semantics.contentDescription
import androidx.compose.ui.semantics.semantics
import androidx.compose.ui.semantics.stateDescription
import androidx.compose.ui.text.font.FontWeight
import androidx.compose.ui.text.rememberTextMeasurer
import androidx.compose.ui.text.style.TextDirection
import androidx.compose.ui.unit.IntSize
import androidx.compose.ui.unit.dp
import org.rustmath.model.PlotDataDto
import org.rustmath.model.PlotMarkerDto
import org.rustmath.model.PlotParamSnapshotDto
import org.rustmath.ui.MathLayout
import org.rustmath.ui.i18n.UiStrings
import org.rustmath.ui.icons.RustMathIcons
import org.rustmath.ui.math.rememberMathFontSet
import org.rustmath.ui.motion.pressBounce
import org.rustmath.ui.motion.rememberFluidHaptics
import org.rustmath.ui.theme.LocalSemanticColors

private fun List<PlotParamSnapshotDto>.forStep(index: Int?, current: Int): Int {
    if (index == null || getOrNull(current)?.markers?.any { it.stepIndex == index } == true) return current
    val match = indexOfFirst { snapshot -> snapshot.markers.any { it.stepIndex == index } }
    return if (match >= 0) match else current
}

internal class PlotNavigation(val plot: PlotDataDto) {
    val snapshots = plot.paramSlider?.snapshots.orEmpty()
    val linkedSteps = buildSet<Int> {
        if (snapshots.isEmpty()) plot.markers.mapNotNullTo(this) { it.stepIndex }
        for (snapshot in snapshots) snapshot.markers.mapNotNullTo(this) { it.stepIndex }
    }
    val defaultIndex = (plot.paramSlider?.defaultIndex ?: 0).coerceIn(0, snapshots.lastIndex.coerceAtLeast(0))
    var snapshotIndex by mutableIntStateOf(defaultIndex)
    private var lastStep: Int? = null
    private var lastRequest = 0
    val viewport = mutableStateOf(PlotViewport.fromPlot(plot))
    var size by mutableStateOf(IntSize.Zero)

    fun focus(step: Int?, request: Int) {
        if (step == lastStep && request == lastRequest) return
        lastStep = step
        lastRequest = request
        snapshotIndex = snapshots.forStep(step, snapshotIndex)
    }

    fun zoom(factor: Float) {
        val w = size.width.toFloat()
        val h = size.height.toFloat()
        viewport.value = viewport.value.zoom(factor, w / 2f, h / 2f, w, h)
    }

    fun move(dx: Float, dy: Float) {
        val w = size.width.toFloat()
        val h = size.height.toFloat()
        viewport.value = viewport.value.pan(-dx * w / 4, -dy * h / 4, w, h)
    }

    fun controls(description: String) = Modifier
        .onSizeChanged { size = it }
        .semantics {
            contentDescription = description
            stateDescription = viewport.value.describe(plot, size)
        }
        .onKeyEvent { event ->
            if (event.type != KeyEventType.KeyDown) return@onKeyEvent false
            when (event.key) {
                Key.DirectionLeft -> move(-1f, 0f)
                Key.DirectionRight -> move(1f, 0f)
                Key.DirectionUp -> move(0f, -1f)
                Key.DirectionDown -> move(0f, 1f)
                else -> return@onKeyEvent false
            }
            true
        }
}

@Composable
fun InteractivePlotCard(
    plot: PlotDataDto,
    strings: UiStrings,
    modifier: Modifier = Modifier,
    activeStep: Int? = null,
    stepCount: Int = 0,
    onOpenStep: ((Int) -> Unit)? = null,
    focusRequest: Int = 0,
    onCollapse: (() -> Unit)? = null,
) {
    val navigation = remember(plot) { PlotNavigation(plot) }
    InteractivePlotCard(navigation, strings, modifier, activeStep, stepCount, onOpenStep, focusRequest, onCollapse)
}

@Composable
internal fun InteractivePlotCard(
    navigation: PlotNavigation,
    strings: UiStrings,
    modifier: Modifier = Modifier,
    activeStep: Int?,
    stepCount: Int,
    onOpenStep: ((Int) -> Unit)?,
    focusRequest: Int,
    onCollapse: (() -> Unit)?,
) {
    val plot = navigation.plot
    val paramSlider = plot.paramSlider
    LaunchedEffect(navigation, activeStep, focusRequest) { navigation.focus(activeStep, focusRequest) }
    val snapshot = navigation.snapshots.getOrNull(navigation.snapshotIndex)
    val description = remember(plot, snapshot, strings) { plot.describe(snapshot, strings) }

    fun resetPlotState() {
        navigation.viewport.value = PlotViewport.fromPlot(plot)
        navigation.snapshotIndex = navigation.defaultIndex
    }

    Surface(
        shape = RoundedCornerShape(14.dp),
        color = MaterialTheme.colorScheme.surfaceContainerLow,
        modifier = modifier.fillMaxWidth(),
    ) {
        Column(
            verticalArrangement = Arrangement.spacedBy(10.dp),
            modifier = Modifier.fillMaxWidth().padding(14.dp),
        ) {
            PlotHeader(plot.title, strings, navigation::zoom, navigation::move, ::resetPlotState, onCollapse)
            PlotCanvas(
                plot, snapshot, activeStep, navigation.viewport, ::resetPlotState, onOpenStep,
                navigation.controls(description),
            )
            if (paramSlider != null && navigation.snapshots.size >= 2) {
                PlotParamSliderControls(
                    slider = paramSlider,
                    selectedIndex = navigation.snapshotIndex,
                    onSelectIndex = { navigation.snapshotIndex = it },
                )
            }
            if (onOpenStep != null) {
                StepLinks(snapshot?.markers ?: plot.markers, activeStep, stepCount, strings, onOpenStep)
            }
        }
    }
}

@OptIn(ExperimentalLayoutApi::class)
@Composable
private fun PlotHeader(
    title: String,
    strings: UiStrings,
    onZoom: (Float) -> Unit,
    onMove: (Float, Float) -> Unit,
    onReset: () -> Unit,
    onCollapse: (() -> Unit)?,
) {
    val haptics = rememberFluidHaptics()
    FlowRow(
        modifier = Modifier.fillMaxWidth(),
        horizontalArrangement = Arrangement.SpaceBetween,
        verticalArrangement = Arrangement.spacedBy(4.dp),
        itemVerticalAlignment = Alignment.CenterVertically,
    ) {
        if (title.isNotBlank()) {
            PlotMathText(
                text = title,
                style = MaterialTheme.typography.titleSmall.copy(textDirection = TextDirection.ContentOrLtr),
                fontWeight = FontWeight.SemiBold,
                color = MaterialTheme.colorScheme.onSurface,
                modifier = Modifier.padding(end = 8.dp),
            )
        }
        FlowRow(horizontalArrangement = Arrangement.spacedBy(6.dp), verticalArrangement = Arrangement.spacedBy(4.dp)) {
            PlotControlChip("−", strings.plotZoomOut) { onZoom(1.25f) }
            PlotControlChip("+", strings.plotZoomIn) { onZoom(0.8f) }
            PlotControlChip(strings.plotReset, strings.plotReset, onReset)
            if (onCollapse != null) {
                IconButton(
                    onClick = { haptics.tick(); onCollapse() },
                    modifier = Modifier.pressBounce(),
                ) {
                    Icon(RustMathIcons.Close, contentDescription = strings.hideGraph)
                }
            }
        }
        MathLayout {
            FlowRow(horizontalArrangement = Arrangement.spacedBy(6.dp), verticalArrangement = Arrangement.spacedBy(4.dp)) {
                PlotControlChip("←", strings.plotPanLeft) { onMove(-1f, 0f) }
                PlotControlChip("↑", strings.plotPanUp) { onMove(0f, -1f) }
                PlotControlChip("↓", strings.plotPanDown) { onMove(0f, 1f) }
                PlotControlChip("→", strings.plotPanRight) { onMove(1f, 0f) }
            }
        }
    }
}

@Composable
internal fun PlotCanvas(
    plot: PlotDataDto,
    snapshot: PlotParamSnapshotDto?,
    activeStep: Int?,
    viewport: MutableState<PlotViewport>,
    onReset: () -> Unit,
    onOpenStep: ((Int) -> Unit)?,
    modifier: Modifier,
) {
    val scheme = MaterialTheme.colorScheme
    val colors = LocalSemanticColors.current
    val palette = remember(scheme, colors) { PlotPalette.fromColorScheme(scheme, colors) }
    val textMeasurer = rememberTextMeasurer(cacheSize = 64)
    val fonts = rememberMathFontSet()
    val markers = snapshot?.markers ?: plot.markers
    val openStep by rememberUpdatedState(onOpenStep)
    val reset by rememberUpdatedState(onReset)
    val haptics = rememberFluidHaptics()
    val shape = RoundedCornerShape(10.dp)
    var focused by remember { mutableStateOf(false) }
    Box(
        modifier = modifier.fillMaxWidth().height(248.dp).clip(shape).background(scheme.surface)
            .border(if (focused) 2.dp else 1.dp, if (focused) scheme.primary else scheme.outlineVariant, shape)
            .onFocusChanged { focused = it.isFocused }
            .focusable()
            .pointerInput(viewport) {
                detectTransformGestures { centroid, pan, zoom, _ ->
                    viewport.value = viewport.value.transform(centroid, pan, zoom, size)
                }
            }
            .pointerInput(viewport, plot, snapshot) {
                var pressed = viewport.value to size
                detectTapGestures(
                    onPress = { pressed = viewport.value to size },
                    onDoubleTap = { haptics.tick(); reset() },
                    onTap = { tap ->
                        // Single taps wait for a possible double tap; the plot can move meanwhile.
                        if (pressed != (viewport.value to size)) return@detectTapGestures
                        val hit = viewport.value.markerAt(markers, tap, size, 24.dp.toPx())
                        val index = hit?.stepIndex ?: return@detectTapGestures
                        openStep?.let { haptics.tick(); it(index) }
                    },
                )
            }
            .drawWithCache {
                val cache = PlotDrawCache(this, palette, textMeasurer, fonts)
                onDrawBehind {
                    val raw = viewport.value
                    val view = raw.projected(size.width, size.height)
                    clipRect {
                        drawPlotGridAndAxes(plot, view, cache, raw.equalAspect) { occupied ->
                            drawPlotIntervals(plot.intervals, view, cache)
                            drawShadedRegions(plot.shadingAt(snapshot), view, cache)
                            drawPlotCircles(plot.circles, view, cache)
                            drawPlotSegments(snapshot?.segments ?: plot.segments, view, cache)
                            drawArgandVectors(plot.vectors, view, cache)
                            drawPlotAnnotations(markers, plot.vectors, view, cache, activeStep, occupied)
                        }
                    }
                }
            },
    )
}

@OptIn(ExperimentalLayoutApi::class)
@Composable
private fun StepLinks(
    markers: List<PlotMarkerDto>,
    activeStep: Int?,
    stepCount: Int,
    strings: UiStrings,
    onOpenStep: (Int) -> Unit,
) {
    if (markers.none { it.stepIndex != null }) return
    val haptics = rememberFluidHaptics()
    FlowRow(horizontalArrangement = Arrangement.spacedBy(8.dp)) {
        markers.forEach { marker ->
            val index = marker.stepIndex ?: return@forEach
            TextButton(onClick = { haptics.tick(); onOpenStep(index) }) {
                Column(horizontalAlignment = Alignment.CenterHorizontally) {
                    MathLayout {
                        PlotMathText(marker.displayLabel(), fontWeight = if (index == activeStep) FontWeight.Bold else FontWeight.Normal)
                    }
                    Text(strings.stepOf(index + 1, stepCount), style = MaterialTheme.typography.labelSmall)
                }
            }
        }
    }
}

@Composable
private fun PlotControlChip(
    label: String,
    description: String,
    onClick: () -> Unit,
) {
    val scheme = MaterialTheme.colorScheme
    val haptics = rememberFluidHaptics()
    Surface(
        shape = RoundedCornerShape(8.dp),
        color = scheme.surfaceContainerHigh,
        modifier = Modifier
            .clip(RoundedCornerShape(8.dp))
            .pressBounce()
            .semantics { contentDescription = description }
            .clickable(role = Role.Button) {
                haptics.tick()
                onClick()
            },
    ) {
        Box(Modifier.sizeIn(minWidth = 48.dp, minHeight = 48.dp), contentAlignment = Alignment.Center) {
            Text(
                text = label,
                style = MaterialTheme.typography.labelLarge,
                color = scheme.onSurface,
                modifier = Modifier.padding(horizontal = 9.dp, vertical = 4.dp),
            )
        }
    }
}
