package org.rustmath.ui.plot

import androidx.compose.ui.geometry.Offset
import org.rustmath.model.PlotDataDto
import kotlin.math.abs
import kotlin.math.ceil
import kotlin.math.floor
import kotlin.math.log10
import kotlin.math.pow
import kotlin.math.roundToInt

private const val MIN_SPAN: Float = 0.02f
private const val MAX_SPAN: Float = 500f

/**
 * Immutable 2D world viewport with deterministic world/screen mapping,
 * optional 1:1 aspect ratio lock, bounded zoom/pan, and 1-2-5 nice grid steps.
 */
data class PlotViewport(
    val xMin: Float,
    val xMax: Float,
    val yMin: Float,
    val yMax: Float,
    val equalAspect: Boolean,
) {
    val xSpan: Float get() = (xMax - xMin).coerceAtLeast(MIN_SPAN)
    val ySpan: Float get() = (yMax - yMin).coerceAtLeast(MIN_SPAN)

    /** Adjusts visible bounds to preserve 1:1 world units per pixel when [equalAspect] is set. */
    fun effectiveBounds(width: Float, height: Float): PlotViewport {
        if (!equalAspect || width <= 1f || height <= 1f) return this
        val worldAspect = xSpan / ySpan
        val screenAspect = width / height
        val cx = (xMin + xMax) / 2f
        val cy = (yMin + yMax) / 2f
        return if (screenAspect >= worldAspect) {
            val halfX = (ySpan * screenAspect) / 2f
            copy(xMin = cx - halfX, xMax = cx + halfX)
        } else {
            val halfY = (xSpan / screenAspect) / 2f
            copy(yMin = cy - halfY, yMax = cy + halfY)
        }
    }

    fun worldToScreen(wx: Float, wy: Float, width: Float, height: Float): Offset {
        val eff = effectiveBounds(width, height)
        val sx = ((wx - eff.xMin) / eff.xSpan) * width
        val sy = ((eff.yMax - wy) / eff.ySpan) * height
        return Offset(sx, sy)
    }

    fun screenToWorld(sx: Float, sy: Float, width: Float, height: Float): Pair<Float, Float> {
        val eff = effectiveBounds(width, height)
        val wx = eff.xMin + (sx / width.coerceAtLeast(1f)) * eff.xSpan
        val wy = eff.yMax - (sy / height.coerceAtLeast(1f)) * eff.ySpan
        return wx to wy
    }

    fun pixelsPerWorldX(width: Float, height: Float): Float {
        val eff = effectiveBounds(width, height)
        return width / eff.xSpan
    }

    fun pixelsPerWorldY(width: Float, height: Float): Float {
        val eff = effectiveBounds(width, height)
        return height / eff.ySpan
    }

    fun pan(dxPx: Float, dyPx: Float, width: Float, height: Float): PlotViewport {
        val eff = effectiveBounds(width, height)
        val dxWorld = -dxPx * (eff.xSpan / width.coerceAtLeast(1f))
        val dyWorld = dyPx * (eff.ySpan / height.coerceAtLeast(1f))
        return copy(
            xMin = xMin + dxWorld,
            xMax = xMax + dxWorld,
            yMin = yMin + dyWorld,
            yMax = yMax + dyWorld,
        )
    }

    /** Zooms by [factor] (< 1 zooms in, > 1 zooms out) around screen pixel ([focusX], [focusY]). */
    fun zoom(factor: Float, focusX: Float, focusY: Float, width: Float, height: Float): PlotViewport {
        val safeFactor = factor.coerceIn(0.25f, 4f)
        val newXSpan = (xSpan * safeFactor).coerceIn(MIN_SPAN, MAX_SPAN)
        val newYSpan = (ySpan * safeFactor).coerceIn(MIN_SPAN, MAX_SPAN)
        val (fx, fy) = screenToWorld(focusX, focusY, width, height)
        val rx = ((fx - xMin) / xSpan).coerceIn(0f, 1f)
        val ry = ((fy - yMin) / ySpan).coerceIn(0f, 1f)
        val nxMin = fx - rx * newXSpan
        val nyMin = fy - ry * newYSpan
        return copy(
            xMin = nxMin,
            xMax = nxMin + newXSpan,
            yMin = nyMin,
            yMax = nyMin + newYSpan,
        )
    }

    companion object {
        fun fromPlot(plot: PlotDataDto): PlotViewport {
            val x0 = plot.xMin
            val x1 = if (plot.xMax > plot.xMin + MIN_SPAN) plot.xMax else plot.xMin + 4f
            val y0 = plot.yMin
            val y1 = if (plot.yMax > plot.yMin + MIN_SPAN) plot.yMax else plot.yMin + 4f
            return PlotViewport(x0, x1, y0, y1, plot.equalAspect)
        }
    }
}

/** Picks a clean 1-2-5 scientific grid interval for [span] targeting ~[targetTicks] divisions. */
fun niceGridStep(span: Float, targetTicks: Int = 6): Float {
    val raw = (span / targetTicks.coerceAtLeast(2)).coerceAtLeast(1e-4f)
    val exponent = floor(log10(raw.toDouble())).toInt()
    val magnitude = 10.0.pow(exponent).toFloat()
    val normalized = raw / magnitude
    val nice = when {
        normalized <= 1.5f -> 1f
        normalized <= 3.5f -> 2f
        normalized <= 7.5f -> 5f
        else -> 10f
    }
    return nice * magnitude
}

/** Returns tick coordinates strictly covering [[min], [max]] at [step] spacing (capped at 40). */
fun gridTicks(min: Float, max: Float, step: Float): List<Float> {
    if (step <= 0f || max <= min) return emptyList()
    val first = ceil(min / step).toInt()
    val last = floor(max / step).toInt()
    val count = (last - first + 1).coerceIn(0, 40)
    return List(count) { idx ->
        val value = (first + idx) * step
        if (abs(value) < step * 1e-3f) 0f else value
    }
}

/** Formats a world tick without trailing `.0` or floating-point dust. */
fun formatTick(value: Float): String {
    if (abs(value) < 1e-4f) return "0"
    val rounded = value.roundToInt()
    if (abs(value - rounded) < 1e-3f) {
        return if (rounded < 0) "\u2212${abs(rounded)}" else rounded.toString()
    }
    val hundredths = (value * 100f).roundToInt()
    val sign = if (hundredths < 0) "\u2212" else ""
    val absH = abs(hundredths)
    val whole = absH / 100
    val frac = absH % 100
    return if (frac % 10 == 0) "$sign$whole.${frac / 10}" else "$sign$whole.${frac.toString().padStart(2, '0')}"
}
