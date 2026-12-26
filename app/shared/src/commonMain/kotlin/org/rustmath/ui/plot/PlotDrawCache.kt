package org.rustmath.ui.plot

import androidx.compose.ui.geometry.Rect
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.graphics.Path
import androidx.compose.ui.graphics.PathEffect
import androidx.compose.ui.graphics.StrokeCap
import androidx.compose.ui.graphics.StrokeJoin
import androidx.compose.ui.graphics.drawscope.Stroke
import androidx.compose.ui.text.AnnotatedString
import androidx.compose.ui.text.TextLayoutResult
import androidx.compose.ui.text.TextMeasurer
import androidx.compose.ui.text.TextStyle
import androidx.compose.ui.text.font.FontWeight
import androidx.compose.ui.text.style.TextDirection
import androidx.compose.ui.unit.Density
import androidx.compose.ui.unit.dp
import org.rustmath.model.PlotMarkerDto
import org.rustmath.model.PlotStrokeDto
import org.rustmath.ui.math.MathFontSet
import org.rustmath.ui.theme.FluidEmphasis
import org.rustmath.ui.theme.MathTextSize

/** One instance per canvas drawing cache. No mutable drawing state is shared between plots. */
internal class PlotDrawCache(
    density: Density,
    val palette: PlotPalette,
    private val measurer: TextMeasurer,
    private val fonts: MathFontSet = MathFontSet.Fallback,
) {
    val occupied = ArrayList<Rect>(32)
    private val scratch = Path()
    private val strokes = PlotStrokeDto.entries.associateWith { density.strokeFor(it, palette) }
    val arc = Stroke(width = with(density) { 1.6.dp.toPx() }, cap = StrokeCap.Round)
    val angleColor = palette.secondaryCurve.copy(alpha = FluidEmphasis.GraphArc)
    val bandColor = palette.positiveFill.copy(alpha = FluidEmphasis.GraphBand)
    private val tickStyle = TextStyle(
        color = palette.tickLabel, fontSize = MathTextSize.Tick, fontFamily = fonts.roman,
        textDirection = TextDirection.Ltr,
    )
    private val axisStyle = tickStyle.copy(fontWeight = FontWeight.SemiBold)
    private val markerStyle = TextStyle(
        color = palette.labelText, fontSize = MathTextSize.Tick, fontWeight = FontWeight.Medium,
        textDirection = TextDirection.ContentOrLtr,
    )
    private val ticks = LinkedHashMap<Float, TextLayoutResult>()
    private val axes = mutableMapOf<String, TextLayoutResult>()
    private val markers = mutableMapOf<PlotMarkerDto, TextLayoutResult>()
    private val vectors = mutableMapOf<String, TextLayoutResult>()

    fun path() = scratch.apply { rewind() }

    fun stroke(style: PlotStrokeDto) = strokes.getValue(style)

    fun marker(point: PlotMarkerDto) = markers.getOrPut(point) {
        measurer.measure(plotMathString(point.displayLabel(), fonts), markerStyle, maxLines = 1)
    }

    fun vector(text: String) = vectors.getOrPut(text) {
        measurer.measure(plotMathString(plotMathText(text), fonts), markerStyle, maxLines = 1)
    }

    fun axis(text: String) = axes.getOrPut(text) {
        measurer.measure(plotMathString(plotMathText(text), fonts), axisStyle, maxLines = 1)
    }

    fun tick(value: Float): TextLayoutResult = ticks.getOrPut(value) {
        if (ticks.size >= 64) ticks.remove(ticks.keys.first())
        measurer.measure(AnnotatedString(formatTick(value)), tickStyle, maxLines = 1)
    }
}

private fun Density.strokeFor(style: PlotStrokeDto, palette: PlotPalette): Pair<Color, Stroke> = when (style) {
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
