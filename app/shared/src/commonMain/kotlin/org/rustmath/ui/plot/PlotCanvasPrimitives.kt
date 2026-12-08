package org.rustmath.ui.plot

import androidx.compose.material3.ColorScheme
import androidx.compose.ui.geometry.CornerRadius
import androidx.compose.ui.geometry.Offset
import androidx.compose.ui.geometry.Size
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.graphics.Path
import androidx.compose.ui.graphics.PathEffect
import androidx.compose.ui.graphics.StrokeCap
import androidx.compose.ui.graphics.StrokeJoin
import androidx.compose.ui.graphics.drawscope.DrawScope
import androidx.compose.ui.graphics.drawscope.Stroke
import androidx.compose.ui.text.AnnotatedString
import androidx.compose.ui.text.TextMeasurer
import androidx.compose.ui.text.TextStyle
import androidx.compose.ui.text.drawText
import androidx.compose.ui.text.font.FontWeight
import androidx.compose.ui.unit.dp
import androidx.compose.ui.unit.sp
import org.rustmath.model.PlotCircleDto
import org.rustmath.model.PlotDataDto
import org.rustmath.model.PlotMarkerDto
import org.rustmath.model.PlotMarkerKindDto
import org.rustmath.model.PlotSegmentDto
import org.rustmath.model.PlotShadedRegionDto
import org.rustmath.model.PlotStrokeDto
import org.rustmath.model.PlotVectorDto
import kotlin.math.PI
import kotlin.math.abs
import kotlin.math.atan2
import kotlin.math.cos
import kotlin.math.hypot
import kotlin.math.sin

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
        fun fromColorScheme(scheme: ColorScheme): PlotPalette = PlotPalette(
            grid = scheme.outlineVariant.copy(alpha = 0.45f),
            axis = scheme.onSurface.copy(alpha = 0.72f),
            tickLabel = scheme.onSurfaceVariant,
            primaryCurve = scheme.primary,
            secondaryCurve = scheme.tertiary,
            asymptote = scheme.error.copy(alpha = 0.75f),
            directrix = scheme.secondary.copy(alpha = 0.8f),
            guide = scheme.outline.copy(alpha = 0.55f),
            positiveFill = scheme.primary.copy(alpha = 0.24f),
            negativeFill = scheme.error.copy(alpha = 0.22f),
            markerRing = scheme.surface,
            labelBg = scheme.surfaceContainerHigh.copy(alpha = 0.9f),
            labelText = scheme.onSurface,
            extrema = scheme.tertiary,
            inflection = scheme.secondary,
            focus = scheme.error,
            center = scheme.secondary,
            vertex = scheme.primary,
            splitZero = scheme.error,
            complexRoot = scheme.tertiary,
        )
    }
}

internal fun DrawScope.drawPlotGridAndAxes(
    plot: PlotDataDto,
    viewport: PlotViewport,
    palette: PlotPalette,
    textMeasurer: TextMeasurer,
) {
    val w = size.width
    val h = size.height
    val eff = viewport.effectiveBounds(w, h)
    val xStep = niceGridStep(eff.xSpan, targetTicks = 6)
    val yStep = if (viewport.equalAspect) xStep else niceGridStep(eff.ySpan, targetTicks = 5)
    val xTicks = gridTicks(eff.xMin, eff.xMax, xStep)
    val yTicks = gridTicks(eff.yMin, eff.yMax, yStep)
    val gridStroke = 1.dp.toPx()

    xTicks.forEach { wx ->
        val sx = viewport.worldToScreen(wx, 0f, w, h).x
        drawLine(palette.grid, Offset(sx, 0f), Offset(sx, h), strokeWidth = gridStroke)
    }
    yTicks.forEach { wy ->
        val sy = viewport.worldToScreen(0f, wy, w, h).y
        drawLine(palette.grid, Offset(0f, sy), Offset(w, sy), strokeWidth = gridStroke)
    }

    val origin = viewport.worldToScreen(0f, 0f, w, h)
    val axisStroke = 1.6.dp.toPx()
    val xAxisVisible = origin.y in 0f..h
    val yAxisVisible = origin.x in 0f..w
    if (xAxisVisible) {
        drawLine(palette.axis, Offset(0f, origin.y), Offset(w, origin.y), strokeWidth = axisStroke)
        drawArrowHead(Offset(w - 1.dp.toPx(), origin.y), angleRad = 0f, sizePx = 6.dp.toPx(), color = palette.axis)
    }
    if (yAxisVisible) {
        drawLine(palette.axis, Offset(origin.x, h), Offset(origin.x, 0f), strokeWidth = axisStroke)
        drawArrowHead(Offset(origin.x, 1.dp.toPx()), angleRad = (-PI / 2.0).toFloat(), sizePx = 6.dp.toPx(), color = palette.axis)
    }

    val tickStyle = TextStyle(color = palette.tickLabel, fontSize = 10.sp)
    val labelY = if (xAxisVisible) (origin.y + 4.dp.toPx()).coerceAtMost(h - 15.dp.toPx()) else h - 15.dp.toPx()
    val labelX = if (yAxisVisible) (origin.x + 4.dp.toPx()).coerceAtMost(w - 34.dp.toPx()) else 4.dp.toPx()
    val tickLen = 3.dp.toPx()

    xTicks.forEach { wx ->
        if (abs(wx) < xStep * 1e-3f && yAxisVisible) return@forEach
        val sx = viewport.worldToScreen(wx, 0f, w, h).x
        if (xAxisVisible) {
            drawLine(palette.axis, Offset(sx, origin.y - tickLen), Offset(sx, origin.y + tickLen), strokeWidth = 1.dp.toPx())
        }
        val layout = textMeasurer.measure(AnnotatedString(formatTick(wx)), tickStyle)
        val tx = (sx - layout.size.width / 2f).coerceIn(2f, (w - layout.size.width - 2f).coerceAtLeast(2f))
        if (sx > 18f && sx < w - 18f) {
            drawText(layout, topLeft = Offset(tx, labelY))
        }
    }
    yTicks.forEach { wy ->
        if (abs(wy) < yStep * 1e-3f && xAxisVisible) return@forEach
        val sy = viewport.worldToScreen(0f, wy, w, h).y
        if (yAxisVisible) {
            drawLine(palette.axis, Offset(origin.x - tickLen, sy), Offset(origin.x + tickLen, sy), strokeWidth = 1.dp.toPx())
        }
        val layout = textMeasurer.measure(AnnotatedString(formatTick(wy)), tickStyle)
        val ty = (sy - layout.size.height / 2f).coerceIn(2f, (h - layout.size.height - 2f).coerceAtLeast(2f))
        if (sy > 14f && sy < h - 16f) {
            drawText(layout, topLeft = Offset(labelX, ty))
        }
    }

    val axisLabelStyle = TextStyle(color = palette.axis, fontSize = 11.sp, fontWeight = FontWeight.SemiBold)
    if (plot.xLabel.isNotBlank()) {
        val xl = textMeasurer.measure(AnnotatedString(plot.xLabel), axisLabelStyle)
        val yPos = if (xAxisVisible) (origin.y - xl.size.height - 4.dp.toPx()).coerceAtLeast(3f) else h - xl.size.height - 16.dp.toPx()
        drawText(xl, topLeft = Offset((w - xl.size.width - 8.dp.toPx()).coerceAtLeast(2f), yPos))
    }
    if (plot.yLabel.isNotBlank()) {
        val yl = textMeasurer.measure(AnnotatedString(plot.yLabel), axisLabelStyle)
        val xPos = if (yAxisVisible) (origin.x + 8.dp.toPx()).coerceAtMost((w - yl.size.width - 4f).coerceAtLeast(2f)) else 8.dp.toPx()
        drawText(yl, topLeft = Offset(xPos, 4.dp.toPx()))
    }
}

internal fun DrawScope.drawShadedRegions(
    regions: List<PlotShadedRegionDto>,
    viewport: PlotViewport,
    palette: PlotPalette,
) {
    val w = size.width
    val h = size.height
    regions.forEach { region ->
        if (region.polygon.size < 3) return@forEach
        val path = Path()
        region.polygon.forEachIndexed { idx, pt ->
            val p = viewport.worldToScreen(pt.x, pt.y, w, h)
            if (idx == 0) path.moveTo(p.x, p.y) else path.lineTo(p.x, p.y)
        }
        path.close()
        drawPath(path, color = if (region.positive) palette.positiveFill else palette.negativeFill)
    }
}

internal fun DrawScope.drawPlotCircles(
    circles: List<PlotCircleDto>,
    viewport: PlotViewport,
    palette: PlotPalette,
) {
    val w = size.width
    val h = size.height
    val pxX = viewport.pixelsPerWorldX(w, h)
    val pxY = viewport.pixelsPerWorldY(w, h)
    circles.forEach { circle ->
        val rx = circle.radius * pxX
        val ry = circle.radius * pxY
        if (rx <= 0.5f || ry <= 0.5f) return@forEach
        val center = viewport.worldToScreen(circle.cx, circle.cy, w, h)
        val (color, stroke) = strokeFor(circle.style, palette)
        drawOval(
            color = color,
            topLeft = Offset(center.x - rx, center.y - ry),
            size = Size(rx * 2f, ry * 2f),
            style = stroke,
        )
    }
}

internal fun DrawScope.drawPlotSegments(
    segments: List<PlotSegmentDto>,
    viewport: PlotViewport,
    palette: PlotPalette,
) {
    val w = size.width
    val h = size.height
    val limit = maxOf(w, h) * 4f
    segments.forEach { seg ->
        if (seg.points.size < 2) return@forEach
        val (color, stroke) = strokeFor(seg.style, palette)
        val path = Path()
        var started = false
        seg.points.forEach { pt ->
            val p = viewport.worldToScreen(pt.x, pt.y, w, h)
            val clamped = Offset(p.x.coerceIn(-limit, w + limit), p.y.coerceIn(-limit, h + limit))
            if (!started) {
                path.moveTo(clamped.x, clamped.y)
                started = true
            } else {
                path.lineTo(clamped.x, clamped.y)
            }
        }
        if (seg.closed && started) path.close()
        drawPath(path, color = color, style = stroke)
    }
}

internal fun DrawScope.drawArgandVectors(
    vectors: List<PlotVectorDto>,
    viewport: PlotViewport,
    palette: PlotPalette,
    textMeasurer: TextMeasurer,
) {
    val w = size.width
    val h = size.height
    val origin = viewport.worldToScreen(0f, 0f, w, h)
    vectors.forEach { vec ->
        val tip = viewport.worldToScreen(vec.x, vec.y, w, h)
        val color = if (vec.primary) palette.primaryCurve else palette.secondaryCurve
        val width = if (vec.primary) 2.6.dp.toPx() else 1.8.dp.toPx()
        val dx = tip.x - origin.x
        val dy = tip.y - origin.y
        val len = hypot(dx, dy)
        if (len > 1f) {
            drawLine(color, origin, tip, strokeWidth = width, cap = StrokeCap.Round)
            drawArrowHead(tip, atan2(dy, dx), sizePx = if (vec.primary) 8.dp.toPx() else 6.dp.toPx(), color = color)
        }
        val angleDeg = vec.angleDegrees
        if (vec.primary && angleDeg != null && abs(angleDeg) > 0.5f && len > 20.dp.toPx()) {
            val arcRadius = (len * 0.28f).coerceIn(14.dp.toPx(), 32.dp.toPx())
            drawArc(
                color = palette.secondaryCurve.copy(alpha = 0.85f),
                startAngle = 0f,
                sweepAngle = -angleDeg,
                useCenter = false,
                topLeft = Offset(origin.x - arcRadius, origin.y - arcRadius),
                size = Size(arcRadius * 2f, arcRadius * 2f),
                style = Stroke(width = 1.6.dp.toPx(), cap = StrokeCap.Round),
            )
        }
        if (vec.label.isNotBlank()) {
            drawPillLabel(vec.label, Offset(tip.x + 6.dp.toPx(), tip.y - 16.dp.toPx()), palette, textMeasurer)
        }
    }
}

internal fun DrawScope.drawPlotMarkers(
    markers: List<PlotMarkerDto>,
    viewport: PlotViewport,
    palette: PlotPalette,
    textMeasurer: TextMeasurer,
) {
    val w = size.width
    val h = size.height
    val pad = 12.dp.toPx()
    markers.forEach { marker ->
        val pos = viewport.worldToScreen(marker.x, marker.y, w, h)
        if (pos.x < -pad || pos.x > w + pad || pos.y < -pad || pos.y > h + pad) return@forEach
        val fill = markerColor(marker.kind, palette)
        val radius = 4.2.dp.toPx()
        drawCircle(palette.markerRing, radius = radius + 1.8.dp.toPx(), center = pos)
        if (marker.kind == PlotMarkerKindDto.FOCUS) {
            val diamond = Path().apply {
                moveTo(pos.x, pos.y - radius * 1.25f)
                lineTo(pos.x + radius * 1.25f, pos.y)
                lineTo(pos.x, pos.y + radius * 1.25f)
                lineTo(pos.x - radius * 1.25f, pos.y)
                close()
            }
            drawPath(diamond, color = fill)
        } else {
            drawCircle(fill, radius = radius, center = pos)
            if (marker.kind == PlotMarkerKindDto.SPLIT_ZERO || marker.kind == PlotMarkerKindDto.CENTER) {
                drawCircle(palette.markerRing, radius = radius * 0.45f, center = pos)
            }
        }
        if (marker.label.isNotBlank()) {
            drawPillLabel(marker.label, Offset(pos.x + 6.dp.toPx(), pos.y - 18.dp.toPx()), palette, textMeasurer)
        }
    }
}

private fun DrawScope.strokeFor(style: PlotStrokeDto, palette: PlotPalette): Pair<Color, Stroke> = when (style) {
    PlotStrokeDto.PRIMARY -> palette.primaryCurve to Stroke(
        width = 2.5.dp.toPx(),
        cap = StrokeCap.Round,
        join = StrokeJoin.Round,
    )
    PlotStrokeDto.SECONDARY -> palette.secondaryCurve to Stroke(
        width = 2.0.dp.toPx(),
        cap = StrokeCap.Round,
        join = StrokeJoin.Round,
    )
    PlotStrokeDto.ASYMPTOTE -> palette.asymptote to Stroke(
        width = 1.5.dp.toPx(),
        cap = StrokeCap.Butt,
        pathEffect = PathEffect.dashPathEffect(floatArrayOf(7.dp.toPx(), 5.dp.toPx())),
    )
    PlotStrokeDto.DIRECTRIX -> palette.directrix to Stroke(
        width = 1.5.dp.toPx(),
        cap = StrokeCap.Butt,
        pathEffect = PathEffect.dashPathEffect(floatArrayOf(8.dp.toPx(), 4.dp.toPx(), 2.dp.toPx(), 4.dp.toPx())),
    )
    PlotStrokeDto.GUIDE -> palette.guide to Stroke(
        width = 1.2.dp.toPx(),
        cap = StrokeCap.Round,
        pathEffect = PathEffect.dashPathEffect(floatArrayOf(3.dp.toPx(), 4.dp.toPx())),
    )
}

private fun markerColor(kind: PlotMarkerKindDto, palette: PlotPalette): Color = when (kind) {
    PlotMarkerKindDto.INTERCEPT -> palette.primaryCurve
    PlotMarkerKindDto.LOCAL_MIN, PlotMarkerKindDto.LOCAL_MAX -> palette.extrema
    PlotMarkerKindDto.INFLECTION -> palette.inflection
    PlotMarkerKindDto.CENTER -> palette.center
    PlotMarkerKindDto.FOCUS -> palette.focus
    PlotMarkerKindDto.VERTEX -> palette.vertex
    PlotMarkerKindDto.SPLIT_ZERO -> palette.splitZero
    PlotMarkerKindDto.COMPLEX_ROOT -> palette.complexRoot
}

private fun DrawScope.drawArrowHead(tip: Offset, angleRad: Float, sizePx: Float, color: Color) {
    val spread = 0.45f
    val left = Offset(tip.x - sizePx * cos(angleRad - spread), tip.y - sizePx * sin(angleRad - spread))
    val right = Offset(tip.x - sizePx * cos(angleRad + spread), tip.y - sizePx * sin(angleRad + spread))
    val head = Path().apply {
        moveTo(tip.x, tip.y)
        lineTo(left.x, left.y)
        lineTo(right.x, right.y)
        close()
    }
    drawPath(head, color = color)
}

private fun DrawScope.drawPillLabel(
    text: String,
    preferredTopLeft: Offset,
    palette: PlotPalette,
    textMeasurer: TextMeasurer,
) {
    val style = TextStyle(color = palette.labelText, fontSize = 10.sp, fontWeight = FontWeight.Medium)
    val layout = textMeasurer.measure(AnnotatedString(text), style)
    val hPad = 4.dp.toPx()
    val vPad = 2.dp.toPx()
    val pillW = layout.size.width + hPad * 2f
    val pillH = layout.size.height + vPad * 2f
    val x = preferredTopLeft.x.coerceIn(3f, (size.width - pillW - 3f).coerceAtLeast(3f))
    val y = preferredTopLeft.y.coerceIn(3f, (size.height - pillH - 3f).coerceAtLeast(3f))
    drawRoundRect(
        color = palette.labelBg,
        topLeft = Offset(x, y),
        size = Size(pillW, pillH),
        cornerRadius = CornerRadius(4.dp.toPx(), 4.dp.toPx()),
    )
    drawText(layout, topLeft = Offset(x + hPad, y + vPad))
}
