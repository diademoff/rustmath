package org.rustmath.ui.screens

import androidx.compose.foundation.Canvas
import androidx.compose.foundation.horizontalScroll
import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.Row
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.height
import androidx.compose.foundation.rememberScrollState
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.geometry.Offset
import androidx.compose.ui.geometry.Size
import androidx.compose.ui.graphics.StrokeCap
import androidx.compose.ui.graphics.drawscope.Stroke
import androidx.compose.ui.layout.Layout
import androidx.compose.ui.text.AnnotatedString
import androidx.compose.ui.text.TextStyle
import androidx.compose.ui.text.drawText
import androidx.compose.ui.text.font.FontWeight
import androidx.compose.ui.text.rememberTextMeasurer
import androidx.compose.ui.unit.Constraints
import androidx.compose.ui.unit.dp
import androidx.compose.ui.unit.sp
import org.rustmath.model.EndpointDto
import org.rustmath.model.SignChartDto
import org.rustmath.model.SignIntervalDto
import org.rustmath.model.SignValueDto
import org.rustmath.ui.i18n.UiStrings
import org.rustmath.ui.math.DisplayFormulaView
import kotlin.math.roundToInt

private val AXIS_LEFT_PAD = 10.dp
private val AXIS_RIGHT_PAD = 34.dp

/**
 * One-dimensional sign chart: N critical points split the axis into N + 1 equal-width
 * topological segments, so distant or irrational points never collide.
 */
@Composable
internal fun NumberLineSignChartView(chart: SignChartDto, strings: UiStrings) {
    @Suppress("UNUSED_EXPRESSION")
    strings
    Column(verticalArrangement = Arrangement.spacedBy(6.dp), modifier = Modifier.fillMaxWidth()) {
        NumberLineCanvas(chart)
        PointLabels(chart)
        SignTable(chart)
    }
}

private fun segmentCount(chart: SignChartDto): Int =
    if (chart.points.isNotEmpty()) chart.points.size + 1 else chart.intervals.size.coerceAtLeast(1)

internal fun signSymbol(sign: SignValueDto): String = when (sign) {
    SignValueDto.POS -> "+"
    SignValueDto.NEG -> "\u2212"
    SignValueDto.UNDEFINED -> "\u2205"
}

@Composable
private fun NumberLineCanvas(chart: SignChartDto) {
    val scheme = MaterialTheme.colorScheme
    val textMeasurer = rememberTextMeasurer()
    val segments = segmentCount(chart)
    Canvas(modifier = Modifier.fillMaxWidth().height(64.dp)) {
        val left = AXIS_LEFT_PAD.toPx()
        val axisRight = (size.width - AXIS_RIGHT_PAD.toPx()).coerceAtLeast(left + 1f)
        val axisY = size.height * 0.66f
        fun xAt(fraction: Float) = left + (axisRight - left) * fraction

        chart.intervals.forEachIndexed { index, interval ->
            val start = xAt(index.toFloat() / segments)
            val end = xAt((index + 1).toFloat() / segments)
            if (interval.selected) {
                drawRect(
                    color = scheme.primary.copy(alpha = 0.14f),
                    topLeft = Offset(start, 0f),
                    size = Size(end - start, axisY),
                )
                drawLine(
                    color = scheme.primary,
                    start = Offset(start, axisY),
                    end = Offset(end, axisY),
                    strokeWidth = 5.dp.toPx(),
                    cap = StrokeCap.Round,
                )
            }
        }

        drawLine(
            color = scheme.onSurface,
            start = Offset(left, axisY),
            end = Offset(axisRight, axisY),
            strokeWidth = 1.5.dp.toPx(),
        )
        val arrow = 9.dp.toPx()
        drawLine(scheme.onSurface, Offset(axisRight, axisY), Offset(axisRight - arrow, axisY - arrow), 1.5.dp.toPx(), StrokeCap.Round)
        drawLine(scheme.onSurface, Offset(axisRight, axisY), Offset(axisRight - arrow, axisY + arrow), 1.5.dp.toPx(), StrokeCap.Round)

        val signStyle = TextStyle(fontSize = 17.sp, fontWeight = FontWeight.Bold, color = scheme.onSurface)
        chart.intervals.forEachIndexed { index, interval ->
            val center = xAt((index + 0.5f) / segments)
            val layout = textMeasurer.measure(AnnotatedString(signSymbol(interval.sign)), signStyle)
            drawText(layout, topLeft = Offset(center - layout.size.width / 2f, axisY - layout.size.height - 6.dp.toPx()))
        }

        val variableLayout = textMeasurer.measure(AnnotatedString(chart.variable), TextStyle(fontSize = 13.sp, color = scheme.onSurface))
        drawText(variableLayout, topLeft = Offset(axisRight + 5.dp.toPx(), axisY - variableLayout.size.height / 2f))

        val radius = 5.dp.toPx()
        chart.points.forEachIndexed { index, point ->
            val x = xAt((index + 1).toFloat() / segments)
            when {
                point.isPole -> {
                    drawLine(scheme.error, Offset(x, axisY - 2 * radius), Offset(x, axisY + 2 * radius), 2.dp.toPx())
                    drawLine(scheme.error, Offset(x - radius, axisY - radius), Offset(x + radius, axisY + radius), 1.5.dp.toPx())
                    drawLine(scheme.error, Offset(x - radius, axisY + radius), Offset(x + radius, axisY - radius), 1.5.dp.toPx())
                }

                point.included -> drawCircle(scheme.primary, radius = radius, center = Offset(x, axisY))
                else -> {
                    drawCircle(scheme.surfaceContainerLowest, radius = radius, center = Offset(x, axisY))
                    drawCircle(scheme.onSurface, radius = radius, center = Offset(x, axisY), style = Stroke(width = 2.dp.toPx()))
                }
            }
        }
    }
}

@Composable
private fun PointLabels(chart: SignChartDto) {
    if (chart.points.isEmpty()) return
    val staggered = chart.points.size > 4
    val segments = segmentCount(chart)
    Layout(
        content = {
            chart.points.forEach { point ->
                Column(horizontalAlignment = Alignment.CenterHorizontally) {
                    DisplayFormulaView(point.value, 13.sp, MaterialTheme.colorScheme.onSurfaceVariant)
                    if (point.multiplicity > 1) {
                        Text(
                            text = "(\u00d7${point.multiplicity})",
                            style = MaterialTheme.typography.labelSmall,
                            color = MaterialTheme.colorScheme.primary,
                        )
                    }
                }
            }
        },
        modifier = Modifier.fillMaxWidth(),
    ) { measurables, constraints ->
        val width = constraints.maxWidth
        val leftPx = AXIS_LEFT_PAD.toPx()
        val axisSpan = (width - leftPx - AXIS_RIGHT_PAD.toPx()).coerceAtLeast(1f)
        val cell = (axisSpan / segments).roundToInt().coerceAtLeast(1)
        val placeables = measurables.map { it.measure(Constraints(maxWidth = (cell * 2).coerceAtLeast(40))) }
        val rowHeight = placeables.maxOfOrNull { it.height } ?: 0
        val totalHeight = if (staggered) rowHeight * 2 else rowHeight
        layout(width, totalHeight) {
            placeables.forEachIndexed { index, placeable ->
                val fraction = (index + 1).toFloat() / segments
                val centerX = leftPx + axisSpan * fraction
                val x = (centerX - placeable.width / 2f).roundToInt()
                    .coerceIn(0, (width - placeable.width).coerceAtLeast(0))
                val y = if (staggered && index % 2 == 1) rowHeight else 0
                placeable.placeRelative(x, y)
            }
        }
    }
}

@Composable
private fun SignTable(chart: SignChartDto) {
    if (chart.intervals.isEmpty()) return
    val scheme = MaterialTheme.colorScheme
    Column(verticalArrangement = Arrangement.spacedBy(4.dp)) {
        chart.intervals.forEach { interval ->
            Row(
                verticalAlignment = Alignment.CenterVertically,
                horizontalArrangement = Arrangement.spacedBy(8.dp),
                modifier = Modifier.fillMaxWidth().horizontalScroll(rememberScrollState()),
            ) {
                IntervalBoundsLabel(interval)
                Text(
                    text = signSymbol(interval.sign),
                    style = MaterialTheme.typography.titleMedium,
                    color = when (interval.sign) {
                        SignValueDto.POS -> scheme.primary
                        SignValueDto.NEG -> scheme.error
                        SignValueDto.UNDEFINED -> scheme.onSurfaceVariant
                    },
                )
                interval.testPoint?.let { DisplayFormulaView(it, 14.sp, scheme.onSurfaceVariant) }
                if (interval.testPoint != null && interval.testValue != null) {
                    Text("\u2192", style = MaterialTheme.typography.bodyMedium, color = scheme.onSurfaceVariant)
                }
                interval.testValue?.let { DisplayFormulaView(it, 14.sp, scheme.onSurface) }
            }
        }
    }
}

@Composable
private fun IntervalBoundsLabel(interval: SignIntervalDto) {
    val color = MaterialTheme.colorScheme.onSurfaceVariant
    Row(verticalAlignment = Alignment.CenterVertically, horizontalArrangement = Arrangement.spacedBy(2.dp)) {
        Text(if ((interval.lower as? EndpointDto.Finite)?.inclusive == true) "[" else "(", style = MaterialTheme.typography.bodySmall, color = color)
        EndpointValue(interval.lower, color)
        Text(", ", style = MaterialTheme.typography.bodySmall, color = color)
        EndpointValue(interval.upper, color)
        Text(if ((interval.upper as? EndpointDto.Finite)?.inclusive == true) "]" else ")", style = MaterialTheme.typography.bodySmall, color = color)
    }
}

@Composable
private fun EndpointValue(endpoint: EndpointDto, color: androidx.compose.ui.graphics.Color) {
    when (endpoint) {
        is EndpointDto.NegInf -> Text("\u2212\u221e", style = MaterialTheme.typography.bodySmall, color = color)
        is EndpointDto.PosInf -> Text("+\u221e", style = MaterialTheme.typography.bodySmall, color = color)
        is EndpointDto.Finite -> DisplayFormulaView(endpoint.value, 12.sp, color)
    }
}
