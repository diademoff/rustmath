package org.rustmath.ui.plot

import androidx.compose.ui.unit.IntSize
import org.rustmath.model.PlotDataDto
import org.rustmath.model.PlotParamSnapshotDto
import org.rustmath.ui.i18n.UiStrings

private fun math(text: String) = "\u2066$text\u2069"

// Keep all micro-units for point coordinates; grid labels can be coarser.
private fun Long.decimal(): String {
    val digits = toString().removePrefix("-").padStart(7, '0')
    val sign = if (this < 0) "−" else ""
    return "$sign${digits.dropLast(6)}.${digits.takeLast(6)}".trimEnd('0').trimEnd('.')
}

internal fun PlotViewport.describe(plot: PlotDataDto, size: IntSize): String {
    val bounds = effectiveBounds(size.width.toFloat(), size.height.toFloat())
    return with(bounds) {
        math("${plot.xLabel}: ${formatTick(xMin)} … ${formatTick(xMax)}; ${plot.yLabel}: ${formatTick(yMin)} … ${formatTick(yMax)}")
    }
}

internal fun PlotDataDto.describe(snapshot: PlotParamSnapshotDto?, strings: UiStrings): String = buildList {
    if (title.isNotBlank()) add(math(title))
    if (snapshot != null) {
        if (snapshot.paramValueLabel.isNotBlank()) add(math(snapshot.paramValueLabel))
        if (snapshot.regimeLabel.isNotBlank()) add(snapshot.regimeLabel)
    }
    val curves = snapshot?.segments ?: segments
    if (curves.isNotEmpty()) add("${strings.plotCurves}: ${curves.size}")
    for (marker in snapshot?.markers ?: markers) {
        val point = math("${marker.label} (${marker.xMicros.decimal()}, ${marker.yMicros.decimal()})".trim())
        add(if (marker.open) "$point, ${strings.pointExcluded}" else point)
    }
    for (interval in intervals) {
        val a = interval.leftMicros?.decimal() ?: "−∞"
        val b = interval.rightMicros?.decimal() ?: "+∞"
        add("${strings.plotIntervals}: ${math("$a … $b")}")
    }
    for (region in snapshot?.shaded ?: shaded) {
        val left = region.polygon.minOfOrNull { it.xMicros } ?: continue
        val right = region.polygon.maxOf { it.xMicros }
        val sign = if (region.positive) "+" else "−"
        add("${strings.plotShading}: ${math("$sign, $xLabel: ${left.decimal()} … ${right.decimal()}")}")
    }
    for (v in vectors) add(math("${v.label} (0, 0) → (${v.xMicros.decimal()}, ${v.yMicros.decimal()})"))
    for (c in circles) add(math("○ (${c.cxMicros.decimal()}, ${c.cyMicros.decimal()}), r = ${c.radiusMicros.decimal()}"))
}.joinToString(". ")
