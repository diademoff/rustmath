package org.rustmath.ui.plot

import androidx.compose.ui.geometry.CornerRadius
import androidx.compose.ui.geometry.Offset
import androidx.compose.ui.geometry.Rect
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
import androidx.compose.ui.text.style.TextDirection
import androidx.compose.ui.unit.dp
import androidx.compose.ui.unit.sp
import kotlin.math.PI
import kotlin.math.abs
import kotlin.math.atan2
import kotlin.math.cos
import kotlin.math.hypot
import kotlin.math.sin
import org.rustmath.model.PlotCircleDto
import org.rustmath.model.PlotIntervalDto
import org.rustmath.model.PlotMarkerDto
import org.rustmath.model.PlotMarkerKindDto
import org.rustmath.model.PlotSegmentDto
import org.rustmath.model.PlotShadedRegionDto
import org.rustmath.model.PlotStrokeDto
import org.rustmath.model.PlotVectorDto

internal fun DrawScope.drawPlotIntervals(
    intervals: List<PlotIntervalDto>,
    viewport: PlotViewport,
    palette: PlotPalette,
) {
    if (intervals.isEmpty()) return
    val w = size.width
    val h = size.height
    val eff = viewport.effectiveBounds(w, h)
    val axisY = viewport.worldToScreen(0f, 0f, w, h).y
    val axisVisible = axisY in 0f..h
    val bandColor = palette.positiveFill.copy(alpha = 0.16f)
    val barWidth = 4.dp.toPx()
    val arrowSize = 7.dp.toPx()
    intervals.forEach { interval ->
        val rawLeft = interval.left ?: eff.xMin
        val rawRight = interval.right ?: eff.xMax
        if (rawRight < eff.xMin || rawLeft > eff.xMax) return@forEach
        val sx0 = viewport.worldToScreen(rawLeft.coerceIn(eff.xMin, eff.xMax), 0f, w, h).x
        val sx1 = viewport.worldToScreen(rawRight.coerceIn(eff.xMin, eff.xMax), 0f, w, h).x
        if (sx1 > sx0) {
            drawRect(bandColor, topLeft = Offset(sx0, 0f), size = Size(sx1 - sx0, h))
        }
        if (axisVisible) {
            drawLine(palette.primaryCurve, Offset(sx0, axisY), Offset(sx1, axisY), strokeWidth = barWidth, cap = StrokeCap.Butt)
            if (interval.left == null) {
                drawArrowHead(Offset(sx0 + 2.dp.toPx(), axisY), PI.toFloat(), arrowSize, palette.primaryCurve)
            }
            if (interval.right == null) {
                drawArrowHead(Offset(sx1 - 2.dp.toPx(), axisY), 0f, arrowSize, palette.primaryCurve)
            }
        }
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
    }
}

internal fun DrawScope.drawPlotAnnotations(
    markers: List<PlotMarkerDto>,
    vectors: List<PlotVectorDto>,
    viewport: PlotViewport,
    palette: PlotPalette,
    textMeasurer: TextMeasurer,
    activeStep: Int?,
    occupied: MutableList<Rect>,
) {
    val w = size.width
    val h = size.height
    val pad = 12.dp.toPx()
    val start = occupied.size
    for (marker in markers) {
        val center = viewport.worldToScreen(marker.x, marker.y, w, h)
        occupied.add(Rect(center, pad))
    }
    for (vector in vectors) {
        val tip = viewport.worldToScreen(vector.x, vector.y, w, h)
        occupied.add(Rect(tip, pad))
    }
    markers.forEachIndexed { index, marker ->
        val pos = occupied[start + index].center
        if (pos.x < -pad || pos.x > w + pad || pos.y < -pad || pos.y > h + pad) return@forEachIndexed
        val fill = markerColor(marker.kind, palette)
        val active = activeStep != null && activeStep == marker.stepIndex
        val radius = if (marker.open || active) 5.5.dp.toPx() else 4.2.dp.toPx()
        if (active) {
            drawCircle(palette.axis, radius + 5.dp.toPx(), pos, style = Stroke(1.6.dp.toPx()))
        }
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
            if (marker.open) {
                drawCircle(palette.markerRing, radius = radius - 2.dp.toPx(), center = pos)
            } else if (marker.kind == PlotMarkerKindDto.SPLIT_ZERO || marker.kind == PlotMarkerKindDto.CENTER) {
                drawCircle(palette.markerRing, radius = radius * 0.45f, center = pos)
            }
        }
        if (marker.label.isNotBlank()) drawPillLabel(marker.displayLabel(), pos, palette, textMeasurer, occupied)
    }
    vectors.forEachIndexed { index, vector ->
        val tip = occupied[start + markers.size + index].center
        drawPillLabel(vector.label, tip, palette, textMeasurer, occupied)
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
        pathEffect = PathEffect.dashPathEffect(floatArrayOf(12.dp.toPx(), 5.dp.toPx())),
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

internal fun DrawScope.drawArrowHead(tip: Offset, angleRad: Float, sizePx: Float, color: Color) {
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

internal fun markerLabelBounds(
    point: Offset,
    pill: Size,
    canvas: Size,
    pad: Float,
    occupied: List<Rect>,
): Rect? {
    val gap = 4 * pad
    val right = point.x + gap
    val left = point.x - gap - pill.width
    val above = point.y - gap - pill.height
    val below = point.y + gap
    fun place(x: Float, y: Float) = plotLabelBounds(Rect(Offset(x, y), pill), canvas, pad, occupied)
    return place(right, above) ?: place(left, above) ?: place(right, below) ?: place(left, below)
}

private fun DrawScope.drawPillLabel(
    text: String,
    point: Offset,
    palette: PlotPalette,
    textMeasurer: TextMeasurer,
    occupied: MutableList<Rect>,
) {
    if (text.isBlank() || point.x !in 0f..size.width || point.y !in 0f..size.height) return
    val style = TextStyle(
        color = palette.labelText, fontSize = 10.sp, fontWeight = FontWeight.Medium,
        textDirection = TextDirection.ContentOrLtr,
    )
    val layout = textMeasurer.measure(AnnotatedString(text), style)
    val hPad = 4.dp.toPx()
    val vPad = 2.dp.toPx()
    val pillW = layout.size.width + hPad * 2f
    val pillH = layout.size.height + vPad * 2f
    val rect = markerLabelBounds(point, Size(pillW, pillH), size, hPad, occupied) ?: return
    occupied.add(rect)
    drawRoundRect(
        color = palette.labelBg,
        topLeft = rect.topLeft,
        size = rect.size,
        cornerRadius = CornerRadius(4.dp.toPx(), 4.dp.toPx()),
    )
    drawText(layout, topLeft = rect.topLeft + Offset(hPad, vPad))
}
