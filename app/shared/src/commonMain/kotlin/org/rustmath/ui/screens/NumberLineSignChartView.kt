package org.rustmath.ui.screens

import androidx.compose.foundation.Canvas
import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.Row
import androidx.compose.foundation.layout.Spacer
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.height
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.rememberScrollState
import androidx.compose.foundation.selection.selectable
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Surface
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableIntStateOf
import androidx.compose.runtime.remember
import androidx.compose.runtime.setValue
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.draw.drawBehind
import androidx.compose.ui.geometry.Offset
import androidx.compose.ui.geometry.Size
import androidx.compose.ui.graphics.StrokeCap
import androidx.compose.ui.graphics.drawscope.Stroke
import androidx.compose.ui.layout.Layout
import androidx.compose.ui.semantics.LiveRegionMode
import androidx.compose.ui.semantics.Role
import androidx.compose.ui.semantics.clearAndSetSemantics
import androidx.compose.ui.semantics.contentDescription
import androidx.compose.ui.semantics.liveRegion
import androidx.compose.ui.semantics.semantics
import androidx.compose.ui.semantics.stateDescription
import androidx.compose.ui.text.AnnotatedString
import androidx.compose.ui.text.TextStyle
import androidx.compose.ui.text.drawText
import androidx.compose.ui.text.font.FontWeight
import androidx.compose.ui.text.rememberTextMeasurer
import androidx.compose.ui.unit.Constraints
import androidx.compose.ui.unit.dp
import kotlin.math.roundToInt
import org.rustmath.export.LatexDisplayFormatter
import org.rustmath.model.CriticalPointDto
import org.rustmath.model.EndpointDto
import org.rustmath.model.SignChartDto
import org.rustmath.model.SignIntervalDto
import org.rustmath.model.SignValueDto
import org.rustmath.ui.MathLayout
import org.rustmath.ui.MathScroll
import org.rustmath.ui.components.StatusBadge
import org.rustmath.ui.i18n.UiStrings
import org.rustmath.ui.math.DisplayFormulaView
import org.rustmath.ui.math.LocalFormulaLocale
import org.rustmath.ui.motion.lazyAnimateFloatAsState
import org.rustmath.ui.motion.rememberFluidHaptics
import org.rustmath.ui.overflowScroll
import org.rustmath.ui.theme.FluidSemanticColors
import org.rustmath.ui.theme.FluidShapes
import org.rustmath.ui.theme.FluidTone
import org.rustmath.ui.theme.LocalSemanticColors
import org.rustmath.ui.theme.MathTextSize

private val AXIS_LEFT_PAD = 10.dp
private val AXIS_RIGHT_PAD = 34.dp

/**
 * One-dimensional sign chart: N critical points split the axis into N + 1 equal-width
 * topological segments, so distant or irrational points never collide.
 */
@Composable
internal fun NumberLineSignChartView(chart: SignChartDto, strings: UiStrings) {
    var selected by remember(chart) { mutableIntStateOf(-1) }
    val haptics = rememberFluidHaptics()
    Column(verticalArrangement = Arrangement.spacedBy(6.dp), modifier = Modifier.fillMaxWidth()) {
        MathLayout {
            NumberLine(chart, strings, selected) { index ->
                haptics.tick()
                selected = if (index == selected) -1 else index
            }
        }
        chart.points.getOrNull(selected)?.let { point ->
            PointExplanation(chart.variable, point, strings)
        }
        MathLayout { SignTable(chart, strings) }
    }
}

internal fun CriticalPointDto.description(strings: UiStrings): String {
    val status = when {
        isPole -> strings.rootCheckOutsideDomain
        included -> strings.pointIncluded
        else -> strings.pointExcluded
    }
    return if (multiplicity > 1) "$status · ${strings.labelPrefix(strings.multiplicity)}$multiplicity" else status
}

@Composable
private fun PointExplanation(variable: String, point: CriticalPointDto, strings: UiStrings) {
    val semantic = LocalSemanticColors.current
    val (text, background) = when {
        point.isPole -> semantic.warning
        point.included -> semantic.success
        else -> FluidTone(MaterialTheme.colorScheme.onSurfaceVariant, MaterialTheme.colorScheme.surfaceVariant)
    }
    Surface(
        shape = FluidShapes.CardCompact,
        color = background,
        contentColor = text,
        modifier = Modifier.fillMaxWidth().semantics(mergeDescendants = true) { liveRegion = LiveRegionMode.Polite },
    ) {
        Column(Modifier.padding(horizontal = 12.dp, vertical = 8.dp)) {
            MathScroll {
                Row(verticalAlignment = Alignment.CenterVertically) {
                    Text("$variable = ", style = MaterialTheme.typography.bodyMedium)
                    DisplayFormulaView(point.value, MathTextSize.Inline, text)
                }
            }
            Text(point.description(strings), style = MaterialTheme.typography.bodySmall)
        }
    }
}

private fun segmentCount(chart: SignChartDto): Int =
    if (chart.points.isNotEmpty()) chart.points.size + 1 else chart.intervals.size.coerceAtLeast(1)

internal fun signSymbol(sign: SignValueDto): String = when (sign) {
    SignValueDto.POS -> "+"
    SignValueDto.NEG -> "\u2212"
    SignValueDto.UNDEFINED -> "\u2205"
}

internal fun FluidSemanticColors.signTone(sign: SignValueDto): FluidTone = when (sign) {
    SignValueDto.POS -> positive
    SignValueDto.NEG -> negative
    SignValueDto.UNDEFINED -> warning
}

@Composable
private fun NumberLineCanvas(chart: SignChartDto) {
    val scheme = MaterialTheme.colorScheme
    val semantic = LocalSemanticColors.current
    val textMeasurer = rememberTextMeasurer()
    val signStyle = TextStyle(fontSize = MathTextSize.Explanation, fontWeight = FontWeight.Bold)
    val signs = remember(semantic, textMeasurer) {
        SignValueDto.entries.associateWith {
            textMeasurer.measure(AnnotatedString(signSymbol(it)), signStyle.copy(color = semantic.signTone(it).ink))
        }
    }
    val variableLayout = remember(chart.variable, textMeasurer, scheme.onSurface) {
        textMeasurer.measure(AnnotatedString(chart.variable), TextStyle(fontSize = MathTextSize.Detail, color = scheme.onSurface))
    }
    val segments = segmentCount(chart)
    Canvas(modifier = Modifier.fillMaxWidth().height(64.dp)) {
        val left = AXIS_LEFT_PAD.toPx()
        val axisRight = (size.width - AXIS_RIGHT_PAD.toPx()).coerceAtLeast(left + 1f)
        val axisY = size.height * 0.66f
        fun xAt(fraction: Float) = left + (axisRight - left) * fraction

        chart.intervals.forEachIndexed { index, interval ->
            if (!interval.selected) return@forEachIndexed
            val start = xAt(index.toFloat() / segments)
            val end = xAt((index + 1).toFloat() / segments)
            val tone = semantic.signTone(interval.sign)
            drawRect(tone.container, Offset(start, 0f), Size(end - start, axisY))
            drawLine(tone.ink, Offset(start, axisY), Offset(end, axisY), 5.dp.toPx(), StrokeCap.Round)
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

        chart.intervals.forEachIndexed { index, interval ->
            val center = xAt((index + 0.5f) / segments)
            val layout = signs.getValue(interval.sign)
            drawText(layout, topLeft = Offset(center - layout.size.width / 2f, axisY - layout.size.height - 6.dp.toPx()))
        }

        drawText(variableLayout, topLeft = Offset(axisRight + 5.dp.toPx(), axisY - variableLayout.size.height / 2f))

        val radius = 5.dp.toPx()
        chart.points.forEachIndexed { index, point ->
            val x = xAt((index + 1).toFloat() / segments)
            when {
                point.isPole -> {
                    drawLine(semantic.warning.ink, Offset(x, axisY - 2 * radius), Offset(x, axisY + 2 * radius), 2.dp.toPx())
                    drawLine(semantic.warning.ink, Offset(x - radius, axisY - radius), Offset(x + radius, axisY + radius), 1.5.dp.toPx())
                    drawLine(semantic.warning.ink, Offset(x - radius, axisY + radius), Offset(x + radius, axisY - radius), 1.5.dp.toPx())
                }

                point.included -> drawCircle(semantic.success.ink, radius = radius, center = Offset(x, axisY))
                else -> {
                    drawCircle(scheme.surface, radius = radius, center = Offset(x, axisY))
                    drawCircle(scheme.onSurface, radius = radius, center = Offset(x, axisY), style = Stroke(width = 2.dp.toPx()))
                }
            }
        }
    }
}

@Composable
private fun NumberLine(chart: SignChartDto, strings: UiStrings, selected: Int, onSelect: (Int) -> Unit) {
    if (chart.points.isEmpty()) return NumberLineCanvas(chart)
    val segments = segmentCount(chart)
    Layout(
        content = {
            NumberLineCanvas(chart)
            chart.points.forEachIndexed { index, point ->
                PointTarget(chart.variable, point, strings, index == selected) { onSelect(index) }
            }
        },
        modifier = Modifier.fillMaxWidth().overflowScroll(rememberScrollState()),
    ) { measurables, constraints ->
        // Keep the marker and its label in a single non-overlapping touch target.
        val target = 48.dp.roundToPx()
        val labels = measurables.drop(1).map { it.measure(Constraints(minWidth = target, maxWidth = 144.dp.roundToPx())) }
        val cell = labels.maxOf { it.width }
        val padding = (AXIS_LEFT_PAD + AXIS_RIGHT_PAD).roundToPx()
        val width = maxOf(constraints.minWidth, padding + cell * segments)
        val canvas = measurables.first().measure(Constraints.fixedWidth(width))
        val top = (canvas.height * 0.66f - target / 2f).roundToInt()
        val leftPx = AXIS_LEFT_PAD.toPx()
        val span = width - leftPx - AXIS_RIGHT_PAD.toPx()
        layout(width, top + labels.maxOf { it.height }) {
            canvas.place(0, 0)
            labels.forEachIndexed { index, label ->
                val center = leftPx + span * (index + 1) / segments
                label.place((center - label.width / 2f).roundToInt(), top)
            }
        }
    }
}

@Composable
private fun PointTarget(variable: String, point: CriticalPointDto, strings: UiStrings, active: Boolean, onClick: () -> Unit) {
    val scheme = MaterialTheme.colorScheme
    val locale = LocalFormulaLocale.current
    val value = remember(point, locale) { LatexDisplayFormatter.node(point.value, locale) }
    val highlight by lazyAnimateFloatAsState(if (active) 1f else 0f)
    Column(
        horizontalAlignment = Alignment.CenterHorizontally,
        modifier = Modifier
            .selectable(selected = active, role = Role.Button, onClick = onClick)
            .clearAndSetSemantics {
                contentDescription = "\u2066$variable = $value\u2069. ${point.description(strings)}"
            }
            .drawBehind {
                val alpha = highlight.coerceIn(0f, 1f)
                if (alpha > 0f) {
                    drawCircle(
                        scheme.onSurface, 14.dp.toPx(), Offset(size.width / 2, 24.dp.toPx()),
                        alpha = alpha, style = Stroke(2.dp.toPx()),
                    )
                }
            },
    ) {
        Spacer(Modifier.height(52.dp))
        DisplayFormulaView(point.value, MathTextSize.Detail, scheme.onSurface)
        if (point.multiplicity > 1) {
            Text("(\u00d7${point.multiplicity})", style = MaterialTheme.typography.labelSmall, color = scheme.onSurfaceVariant)
        }
    }
}

@Composable
private fun SignTable(chart: SignChartDto, strings: UiStrings) {
    if (chart.intervals.isEmpty()) return
    val scheme = MaterialTheme.colorScheme
    Column(verticalArrangement = Arrangement.spacedBy(4.dp)) {
        chart.intervals.forEach { interval ->
            Row(
                verticalAlignment = Alignment.CenterVertically,
                horizontalArrangement = Arrangement.spacedBy(8.dp),
                modifier = Modifier.fillMaxWidth().overflowScroll(rememberScrollState())
                    .semantics(mergeDescendants = true) {
                        stateDescription = if (interval.selected) strings.intervalIncluded else strings.intervalExcluded
                    },
            ) {
                Text(
                    if (interval.selected) "✓" else "×",
                    modifier = Modifier.clearAndSetSemantics {},
                    color = scheme.onSurface,
                    fontWeight = FontWeight.Bold,
                )
                IntervalBoundsLabel(interval)
                StatusBadge(signSymbol(interval.sign), LocalSemanticColors.current.signTone(interval.sign))
                interval.testPoint?.let { point ->
                    Row(
                        verticalAlignment = Alignment.CenterVertically,
                        horizontalArrangement = Arrangement.spacedBy(2.dp),
                    ) {
                        Text(
                            text = "${chart.variable} =",
                            style = MaterialTheme.typography.bodySmall,
                            color = scheme.onSurfaceVariant,
                        )
                        DisplayFormulaView(point, MathTextSize.Detail, scheme.onSurfaceVariant)
                    }
                }
                if (interval.testPoint != null && interval.testValue != null) {
                    Text("\u2192", style = MaterialTheme.typography.bodyMedium, color = scheme.onSurfaceVariant)
                }
                interval.testValue?.let { DisplayFormulaView(it, MathTextSize.Detail, scheme.onSurface) }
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
        is EndpointDto.Finite -> DisplayFormulaView(endpoint.value, MathTextSize.Tick, color)
    }
}
