package org.rustmath.ui.plot

import androidx.compose.foundation.Canvas
import androidx.compose.foundation.background
import androidx.compose.foundation.border
import androidx.compose.foundation.clickable
import androidx.compose.foundation.gestures.detectTapGestures
import androidx.compose.foundation.gestures.detectTransformGestures
import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.Row
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.height
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.shape.RoundedCornerShape
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Surface
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.remember
import androidx.compose.runtime.setValue
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.draw.clip
import androidx.compose.ui.graphics.drawscope.clipRect
import androidx.compose.ui.input.pointer.pointerInput
import androidx.compose.ui.layout.onSizeChanged
import androidx.compose.ui.semantics.contentDescription
import androidx.compose.ui.semantics.semantics
import androidx.compose.ui.text.font.FontWeight
import androidx.compose.ui.text.rememberTextMeasurer
import androidx.compose.ui.text.style.TextOverflow
import androidx.compose.ui.unit.IntSize
import androidx.compose.ui.unit.dp
import org.rustmath.model.PlotDataDto
import org.rustmath.ui.i18n.UiStrings

/**
 * Interactive 2D mathematical plot card supporting pinch-zoom, drag-pan,
 * double-tap reset, and explicit `-` / `+` / `Reset` controls.
 */
@Composable
fun InteractivePlotCard(
    plot: PlotDataDto,
    strings: UiStrings,
    modifier: Modifier = Modifier,
) {
    val scheme = MaterialTheme.colorScheme
    val palette = remember(scheme) { PlotPalette.fromColorScheme(scheme) }
    val textMeasurer = rememberTextMeasurer()
    var viewport by remember(plot) { mutableStateOf(PlotViewport.fromPlot(plot)) }
    var canvasSize by remember { mutableStateOf(IntSize.Zero) }

    fun zoomAroundCenter(factor: Float) {
        val w = canvasSize.width.toFloat().coerceAtLeast(1f)
        val h = canvasSize.height.toFloat().coerceAtLeast(1f)
        viewport = viewport.zoom(factor, w / 2f, h / 2f, w, h)
    }

    Surface(
        shape = RoundedCornerShape(14.dp),
        color = scheme.surfaceContainerLow,
        modifier = modifier.fillMaxWidth(),
    ) {
        Column(
            verticalArrangement = Arrangement.spacedBy(10.dp),
            modifier = Modifier.fillMaxWidth().padding(14.dp),
        ) {
            Row(
                modifier = Modifier.fillMaxWidth(),
                horizontalArrangement = Arrangement.SpaceBetween,
                verticalAlignment = Alignment.CenterVertically,
            ) {
                Text(
                    text = plot.title,
                    style = MaterialTheme.typography.titleSmall,
                    fontWeight = FontWeight.SemiBold,
                    color = scheme.onSurface,
                    maxLines = 1,
                    overflow = TextOverflow.Ellipsis,
                    modifier = Modifier.weight(1f).padding(end = 8.dp),
                )
                Row(horizontalArrangement = Arrangement.spacedBy(6.dp), verticalAlignment = Alignment.CenterVertically) {
                    PlotControlChip(
                        label = "\u2212",
                        description = strings.plotZoomOut,
                        onClick = { zoomAroundCenter(1.25f) },
                    )
                    PlotControlChip(
                        label = "+",
                        description = strings.plotZoomIn,
                        onClick = { zoomAroundCenter(0.8f) },
                    )
                    PlotControlChip(
                        label = strings.plotReset,
                        description = strings.plotReset,
                        onClick = { viewport = PlotViewport.fromPlot(plot) },
                    )
                }
            }

            Canvas(
                modifier = Modifier
                    .fillMaxWidth()
                    .height(248.dp)
                    .clip(RoundedCornerShape(10.dp))
                    .background(scheme.surface)
                    .border(1.dp, scheme.outlineVariant.copy(alpha = 0.6f), RoundedCornerShape(10.dp))
                    .onSizeChanged { canvasSize = it }
                    .pointerInput(plot) {
                        detectTransformGestures { centroid, pan, zoom, _ ->
                            val w = size.width.toFloat().coerceAtLeast(1f)
                            val h = size.height.toFloat().coerceAtLeast(1f)
                            var next = viewport
                            if (pan.x != 0f || pan.y != 0f) {
                                next = next.pan(pan.x, pan.y, w, h)
                            }
                            if (zoom != 1f && zoom > 0.01f) {
                                next = next.zoom(1f / zoom, centroid.x, centroid.y, w, h)
                            }
                            viewport = next
                        }
                    }
                    .pointerInput(plot) {
                        detectTapGestures(onDoubleTap = { viewport = PlotViewport.fromPlot(plot) })
                    },
            ) {
                clipRect {
                    drawPlotGridAndAxes(plot, viewport, palette, textMeasurer)
                    drawShadedRegions(plot.shaded, viewport, palette)
                    drawPlotCircles(plot.circles, viewport, palette)
                    drawPlotSegments(plot.segments, viewport, palette)
                    drawArgandVectors(plot.vectors, viewport, palette, textMeasurer)
                    drawPlotMarkers(plot.markers, viewport, palette, textMeasurer)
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
    Surface(
        shape = RoundedCornerShape(8.dp),
        color = scheme.surfaceContainerHigh,
        modifier = Modifier
            .clip(RoundedCornerShape(8.dp))
            .semantics { contentDescription = description }
            .clickable(onClick = onClick),
    ) {
        Text(
            text = label,
            style = MaterialTheme.typography.labelMedium,
            color = scheme.onSurface,
            modifier = Modifier.padding(horizontal = 9.dp, vertical = 4.dp),
        )
    }
}
