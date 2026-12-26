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
import androidx.compose.ui.platform.LocalDensity
import androidx.compose.ui.semantics.LiveRegionMode
import androidx.compose.ui.semantics.Role
import androidx.compose.ui.semantics.clearAndSetSemantics
import androidx.compose.ui.semantics.contentDescription
import androidx.compose.ui.semantics.liveRegion
import androidx.compose.ui.semantics.semantics
import androidx.compose.ui.semantics.stateDescription
import androidx.compose.ui.text.AnnotatedString
import androidx.compose.ui.text.TextLayoutResult
import androidx.compose.ui.text.TextStyle
import androidx.compose.ui.text.drawText
import androidx.compose.ui.text.font.FontWeight
import androidx.compose.ui.text.rememberTextMeasurer
import androidx.compose.ui.unit.Constraints
import androidx.compose.ui.unit.Dp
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
import org.rustmath.ui.math.DisplayText
import org.rustmath.ui.math.LocalFormulaLocale
import org.rustmath.ui.math.rememberMathFontSet
import org.rustmath.ui.motion.lazyAnimateFloatAsState
import org.rustmath.ui.motion.rememberFluidHaptics
import org.rustmath.ui.overflowScroll
import org.rustmath.ui.plot.plotMathString
import org.rustmath.ui.theme.FluidSemanticColors
import org.rustmath.ui.theme.FluidShapes
import org.rustmath.ui.theme.FluidSize
import org.rustmath.ui.theme.FluidSpacing
import org.rustmath.ui.theme.FluidTone
import org.rustmath.ui.theme.LocalSemanticColors
import org.rustmath.ui.theme.MathTextSize
import org.rustmath.ui.theme.NumberLineMetrics

/**
 * One-dimensional sign chart: N critical points split the axis into N + 1 equal-width
 * topological segments, so distant or irrational points never collide.
 */
@Composable
internal fun NumberLineSignChartView(chart: SignChartDto, strings: UiStrings) {
    var selected by remember(chart) { mutableIntStateOf(-1) }
    val haptics = rememberFluidHaptics()
    Column(verticalArrangement = Arrangement.spacedBy(FluidSpacing.Small), modifier = Modifier.fillMaxWidth()) {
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
        Column(Modifier.padding(horizontal = FluidSpacing.Medium, vertical = FluidSpacing.Small)) {
            MathScroll {
                Row(verticalAlignment = Alignment.CenterVertically) {
                    DisplayText(variable, MathTextSize.Inline, text, italic = true)
                    DisplayText(" = ", MathTextSize.Inline, text)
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
private fun NumberLineCanvas(chart: SignChartDto, end: Dp, variableLayout: TextLayoutResult) {
    val scheme = MaterialTheme.colorScheme
    val semantic = LocalSemanticColors.current
    val textMeasurer = rememberTextMeasurer()
    val signStyle = TextStyle(fontSize = MathTextSize.Explanation, fontWeight = FontWeight.Bold)
    val signs = remember(semantic, textMeasurer) {
        SignValueDto.entries.associateWith {
            textMeasurer.measure(AnnotatedString(signSymbol(it)), signStyle.copy(color = semantic.signTone(it).ink))
        }
    }
    val height = with(LocalDensity.current) {
        maxOf(NumberLineMetrics.Height, (signs.values.maxOf { it.size.height }.toDp() + FluidSpacing.Small) / NumberLineMetrics.AxisFraction)
    }
    val density = LocalDensity.current
    val pointOutline = remember(density) { with(density) { Stroke(FluidSize.Stroke.toPx()) } }
    val segments = segmentCount(chart)
    Canvas(modifier = Modifier.fillMaxWidth().height(height)) {
        val left = NumberLineMetrics.Start.toPx()
        val axisRight = (size.width - end.toPx()).coerceAtLeast(left + 1f)
        val axisY = size.height * NumberLineMetrics.AxisFraction
        fun xAt(fraction: Float) = left + (axisRight - left) * fraction

        chart.intervals.forEachIndexed { index, interval ->
            if (!interval.selected) return@forEachIndexed
            val start = xAt(index.toFloat() / segments)
            val end = xAt((index + 1).toFloat() / segments)
            val tone = semantic.signTone(interval.sign)
            drawRect(tone.container, Offset(start, 0f), Size(end - start, axisY))
            drawLine(tone.ink, Offset(start, axisY), Offset(end, axisY), NumberLineMetrics.Band.toPx(), StrokeCap.Round)
        }

        drawLine(
            color = scheme.onSurface,
            start = Offset(left, axisY),
            end = Offset(axisRight, axisY),
            strokeWidth = NumberLineMetrics.Ink.toPx(),
        )
        val arrow = NumberLineMetrics.ArrowHead.toPx()
        drawLine(scheme.onSurface, Offset(axisRight, axisY), Offset(axisRight - arrow, axisY - arrow), NumberLineMetrics.Ink.toPx(), StrokeCap.Round)
        drawLine(scheme.onSurface, Offset(axisRight, axisY), Offset(axisRight - arrow, axisY + arrow), NumberLineMetrics.Ink.toPx(), StrokeCap.Round)

        chart.intervals.forEachIndexed { index, interval ->
            val center = xAt((index + 0.5f) / segments)
            val layout = signs.getValue(interval.sign)
            drawText(layout, topLeft = Offset(center - layout.size.width / 2f, axisY - layout.size.height - FluidSpacing.Tight.toPx()))
        }

        drawText(variableLayout, topLeft = Offset(axisRight + FluidSpacing.Tight.toPx(), axisY - variableLayout.size.height / 2f))

        val radius = NumberLineMetrics.PointRadius.toPx()
        chart.points.forEachIndexed { index, point ->
            val x = xAt((index + 1).toFloat() / segments)
            when {
                point.isPole -> {
                    drawLine(semantic.warning.ink, Offset(x, axisY - 2 * radius), Offset(x, axisY + 2 * radius), FluidSize.Stroke.toPx())
                    drawLine(semantic.warning.ink, Offset(x - radius, axisY - radius), Offset(x + radius, axisY + radius), NumberLineMetrics.Ink.toPx())
                    drawLine(semantic.warning.ink, Offset(x - radius, axisY + radius), Offset(x + radius, axisY - radius), NumberLineMetrics.Ink.toPx())
                }

                point.included -> drawCircle(semantic.success.ink, radius = radius, center = Offset(x, axisY))
                else -> {
                    drawCircle(scheme.surface, radius = radius, center = Offset(x, axisY))
                    drawCircle(scheme.onSurface, radius = radius, center = Offset(x, axisY), style = pointOutline)
                }
            }
        }
    }
}

@Composable
private fun NumberLine(chart: SignChartDto, strings: UiStrings, selected: Int, onSelect: (Int) -> Unit) {
    val measurer = rememberTextMeasurer()
    val fonts = rememberMathFontSet()
    val ink = MaterialTheme.colorScheme.onSurface
    val variableLayout = remember(chart.variable, measurer, ink, fonts) {
        measurer.measure(
            plotMathString(chart.variable, fonts),
            TextStyle(fontSize = MathTextSize.Detail, color = ink),
        )
    }
    val end = with(LocalDensity.current) {
        maxOf(NumberLineMetrics.End, variableLayout.size.width.toDp() + FluidSpacing.Small)
    }
    if (chart.points.isEmpty()) return NumberLineCanvas(chart, end, variableLayout)
    val segments = segmentCount(chart)
    Layout(
        content = {
            NumberLineCanvas(chart, end, variableLayout)
            chart.points.forEachIndexed { index, point ->
                PointTarget(chart.variable, point, strings, index == selected) { onSelect(index) }
            }
        },
        modifier = Modifier.fillMaxWidth().overflowScroll(rememberScrollState()),
    ) { measurables, constraints ->
        // Keep the marker and its label in a single non-overlapping touch target.
        val target = FluidSize.TouchTarget.roundToPx()
        val labels = measurables.drop(1).map { it.measure(Constraints(minWidth = target)) }
        val cell = labels.maxOf { it.width }
        val padding = (NumberLineMetrics.Start + end).roundToPx()
        val width = maxOf(constraints.minWidth, padding + cell * segments)
        val canvas = measurables.first().measure(Constraints.fixedWidth(width))
        val top = (canvas.height * NumberLineMetrics.AxisFraction - target / 2f).roundToInt()
        val leftPx = NumberLineMetrics.Start.toPx()
        val span = width - leftPx - end.toPx()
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
                        scheme.onSurface, NumberLineMetrics.SelectionRadius.toPx(), Offset(size.width / 2, FluidSize.TouchTarget.toPx() / 2),
                        alpha = alpha, style = Stroke(FluidSize.Stroke.toPx()),
                    )
                }
            },
    ) {
        Spacer(Modifier.height(FluidSize.TouchTarget + FluidSpacing.Tight))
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
    Column(verticalArrangement = Arrangement.spacedBy(FluidSpacing.Tight)) {
        chart.intervals.forEach { interval ->
            Row(
                verticalAlignment = Alignment.CenterVertically,
                horizontalArrangement = Arrangement.spacedBy(FluidSpacing.Small),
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
                        horizontalArrangement = Arrangement.spacedBy(FluidSpacing.Tight),
                    ) {
                        DisplayText(chart.variable, MathTextSize.Detail, scheme.onSurfaceVariant, italic = true)
                        DisplayText("=", MathTextSize.Detail, scheme.onSurfaceVariant)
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
    Row(verticalAlignment = Alignment.CenterVertically, horizontalArrangement = Arrangement.spacedBy(FluidSpacing.Tight)) {
        DisplayText(if ((interval.lower as? EndpointDto.Finite)?.inclusive == true) "[" else "(", MathTextSize.Tick, color)
        EndpointValue(interval.lower, color)
        DisplayText(",", MathTextSize.Tick, color)
        EndpointValue(interval.upper, color)
        DisplayText(if ((interval.upper as? EndpointDto.Finite)?.inclusive == true) "]" else ")", MathTextSize.Tick, color)
    }
}

@Composable
private fun EndpointValue(endpoint: EndpointDto, color: androidx.compose.ui.graphics.Color) {
    when (endpoint) {
        is EndpointDto.NegInf -> DisplayText("\u2212\u221e", MathTextSize.Tick, color)
        is EndpointDto.PosInf -> DisplayText("+\u221e", MathTextSize.Tick, color)
        is EndpointDto.Finite -> DisplayFormulaView(endpoint.value, MathTextSize.Tick, color)
    }
}
