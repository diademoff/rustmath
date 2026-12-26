package org.rustmath.ui.plot

import androidx.compose.material3.ColorScheme
import androidx.compose.ui.geometry.Offset
import androidx.compose.ui.geometry.Rect
import androidx.compose.ui.geometry.Size
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.graphics.compositeOver
import androidx.compose.ui.graphics.drawscope.DrawScope
import androidx.compose.ui.text.AnnotatedString
import androidx.compose.ui.text.TextMeasurer
import androidx.compose.ui.text.TextStyle
import androidx.compose.ui.text.drawText
import androidx.compose.ui.text.font.FontWeight
import androidx.compose.ui.text.style.TextDirection
import androidx.compose.ui.text.style.TextOverflow
import androidx.compose.ui.unit.Constraints
import androidx.compose.ui.unit.dp
import androidx.compose.ui.unit.sp
import kotlin.math.PI
import org.rustmath.model.PlotDataDto
import org.rustmath.ui.theme.FluidEmphasis
import org.rustmath.ui.theme.FluidSemanticColors
import org.rustmath.ui.theme.ensureForeground
import org.rustmath.ui.theme.semanticColors
import org.rustmath.ui.theme.wcagRelativeLuminance

internal data class PlotPalette(
    val grid: Color,
    val axis: Color,
    val tickLabel: Color,
    val primaryCurve: Color,
    val secondaryCurve: Color,
    val asymptote: Color,
    val directrix: Color,
    val guide: Color,
    val positiveFill: Color,
    val negativeFill: Color,
    val markerRing: Color,
    val labelBg: Color,
    val labelText: Color,
    val extrema: Color,
    val inflection: Color,
    val focus: Color,
    val center: Color,
    val vertex: Color,
    val splitZero: Color,
    val complexRoot: Color,
) {
    companion object {
        fun fromColorScheme(
            scheme: ColorScheme,
            colors: FluidSemanticColors = scheme.semanticColors(wcagRelativeLuminance(scheme.surface) < 0.5f),
        ): PlotPalette {
            fun stroke(color: Color) = ensureForeground(scheme.surface, color.compositeOver(scheme.surface), 3f)
            val primary = stroke(colors.series[0])
            val secondary = stroke(colors.series[1])
            val tertiary = stroke(colors.series[2])
            val focus = stroke(colors.changed.ink)
            return PlotPalette(
                grid = scheme.outlineVariant.copy(alpha = 0.45f),
                axis = stroke(scheme.onSurface.copy(alpha = 0.72f)),
                tickLabel = ensureForeground(scheme.surface, scheme.onSurfaceVariant),
                primaryCurve = primary,
                secondaryCurve = secondary,
                asymptote = stroke(scheme.error.copy(alpha = 0.75f)),
                directrix = stroke(scheme.secondary.copy(alpha = 0.8f)),
                guide = stroke(scheme.outline.copy(alpha = 0.55f)),
                positiveFill = colors.positive.ink.copy(alpha = FluidEmphasis.SelectionFill),
                negativeFill = colors.negative.ink.copy(alpha = FluidEmphasis.SelectionFill),
                markerRing = scheme.surface,
                labelBg = scheme.surfaceContainerHigh,
                labelText = ensureForeground(scheme.surfaceContainerHigh, scheme.onSurface),
                extrema = tertiary,
                inflection = secondary,
                focus = focus,
                center = secondary,
                vertex = primary,
                splitZero = focus,
                complexRoot = tertiary,
            )
        }
    }
}

internal fun DrawScope.drawPlotGridAndAxes(
    plot: PlotDataDto,
    viewport: PlotViewport,
    palette: PlotPalette,
    textMeasurer: TextMeasurer,
    drawData: DrawScope.(MutableList<Rect>) -> Unit,
) {
    val w = size.width
    val h = size.height
    val eff = viewport.effectiveBounds(w, h)
    val xStep = niceGridStep(eff.xSpan, targetTicks = 6)
    val yStep = if (viewport.equalAspect) xStep else niceGridStep(eff.ySpan, targetTicks = 5)
    val xTicks = gridTicks(eff.xMin, eff.xMax, xStep)
    val yTicks = gridTicks(eff.yMin, eff.yMax, yStep)
    val gridStroke = 1.dp.toPx()

    val origin = viewport.worldToScreen(0f, 0f, w, h)
    val xAxisVisible = origin.y in 0f..h
    val yAxisVisible = origin.x in 0f..w
    val tickLen = 3.dp.toPx()
    xTicks.forEach { wx ->
        val sx = viewport.worldToScreen(wx, 0f, w, h).x
        drawLine(palette.grid, Offset(sx, 0f), Offset(sx, h), strokeWidth = gridStroke)
        if (xAxisVisible) {
            drawLine(palette.axis, Offset(sx, origin.y - tickLen), Offset(sx, origin.y + tickLen), strokeWidth = gridStroke)
        }
    }
    yTicks.forEach { wy ->
        val sy = viewport.worldToScreen(0f, wy, w, h).y
        drawLine(palette.grid, Offset(0f, sy), Offset(w, sy), strokeWidth = gridStroke)
        if (yAxisVisible) {
            drawLine(palette.axis, Offset(origin.x - tickLen, sy), Offset(origin.x + tickLen, sy), strokeWidth = gridStroke)
        }
    }
    val axisStroke = 1.6.dp.toPx()
    if (xAxisVisible) {
        drawLine(palette.axis, Offset(0f, origin.y), Offset(w, origin.y), strokeWidth = axisStroke)
        drawArrowHead(Offset(w - gridStroke, origin.y), angleRad = 0f, sizePx = 6.dp.toPx(), color = palette.axis)
    }
    if (yAxisVisible) {
        drawLine(palette.axis, Offset(origin.x, h), Offset(origin.x, 0f), strokeWidth = axisStroke)
        drawArrowHead(Offset(origin.x, gridStroke), angleRad = (-PI / 2.0).toFloat(), sizePx = 6.dp.toPx(), color = palette.axis)
    }
    // Reserve room for the points and their labels before filling in tick labels.
    val occupied = mutableListOf<Rect>()
    drawData(occupied)
    drawAxisLabels(plot, viewport, palette.tickLabel, textMeasurer, origin, xTicks, yTicks, occupied)
}

private fun DrawScope.drawAxisLabels(
    plot: PlotDataDto,
    viewport: PlotViewport,
    color: Color,
    measurer: TextMeasurer,
    origin: Offset,
    xTicks: List<Float>,
    yTicks: List<Float>,
    occupied: MutableList<Rect>,
) {
    val w = size.width
    val h = size.height
    val pad = 4.dp.toPx()
    val x = origin.x.takeIf { it in 0f..w } ?: 0f
    val y = origin.y.takeIf { it in 0f..h } ?: h
    val tick = TextStyle(color = color, fontSize = 10.sp, textDirection = TextDirection.Ltr)
    val name = tick.copy(fontSize = 11.sp, fontWeight = FontWeight.SemiBold)
    fun label(value: String, style: TextStyle, position: (Float, Float) -> Offset) {
        if (value.isBlank()) return
        val layout = measurer.measure(
            AnnotatedString(value), style, maxLines = 1, overflow = TextOverflow.Ellipsis,
            constraints = Constraints(maxWidth = (w - 2 * pad).toInt().coerceAtLeast(0)),
        )
        if (style == tick && layout.hasVisualOverflow) return
        val width = layout.size.width.toFloat()
        val height = layout.size.height.toFloat()
        val bounds = Rect(position(width, height), Size(width, height))
        val rect = plotLabelBounds(bounds, size, pad, occupied) ?: return
        drawText(layout, topLeft = rect.topLeft)
        occupied.add(rect)
    }
    label(plot.xLabel, name) { width, height -> Offset(w - width - 2 * pad, y - height - pad) }
    label(plot.yLabel, name) { _, _ -> Offset(x + 2 * pad, pad) }
    for (wx in xTicks) {
        if (wx == 0f) continue
        val sx = viewport.worldToScreen(wx, 0f, w, h).x
        label(formatTick(wx), tick) { width, _ -> Offset(sx - width / 2, y + pad) }
    }
    for (wy in yTicks) {
        if (wy == 0f) continue
        val sy = viewport.worldToScreen(0f, wy, w, h).y
        label(formatTick(wy), tick) { _, height -> Offset(x + pad, sy - height / 2) }
    }
}

internal fun plotLabelBounds(label: Rect, canvas: Size, pad: Float, occupied: List<Rect>): Rect? {
    val maxLeft = canvas.width - label.width - pad
    val maxTop = canvas.height - label.height - pad
    if (maxLeft < pad || maxTop < pad) return null
    val left = label.left.coerceIn(pad, maxLeft)
    val top = label.top.coerceIn(pad, maxTop)
    val bounds = Rect(Offset(left, top), label.size)
    return bounds.takeUnless { occupied.any(bounds.inflate(pad)::overlaps) }
}
