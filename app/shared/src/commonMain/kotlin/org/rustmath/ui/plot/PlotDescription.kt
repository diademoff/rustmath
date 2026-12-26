package org.rustmath.ui.plot

import androidx.compose.ui.unit.IntSize
import org.rustmath.model.PlotDataDto
import org.rustmath.model.PlotMarkerDto
import org.rustmath.model.PlotMarkerKindDto
import org.rustmath.model.PlotParamSnapshotDto
import org.rustmath.ui.i18n.UiStrings

private fun math(text: String) = "\u2066$text\u2069"

// Keep all micro-units for point coordinates; grid labels can be coarser.
private fun Long.decimal(): String {
    val digits = toString().removePrefix("-").padStart(7, '0')
    val sign = if (this < 0) "−" else ""
    return "$sign${digits.dropLast(6)}.${digits.takeLast(6)}".trimEnd('0').trimEnd('.')
}

internal fun PlotMarkerDto.displayLabel(describe: Boolean = false): String {
    // Extremum labels already contain exact coordinates after a localized prefix.
    if (kind == PlotMarkerKindDto.LOCAL_MIN || kind == PlotMarkerKindDto.LOCAL_MAX) {
        val start = label.indexOf(" (")
        if (start >= 0 && label.endsWith(')') && ',' in label) {
            return label.take(start + 1) + math(label.substring(start + 1))
        }
    }
    val formatted = plotMathText(label)
    if (!describe && formatted.isNotBlank()) return formatted
    return math("$formatted (${xMicros.decimal()}, ${yMicros.decimal()})".trim())
}

internal fun PlotViewport.describe(plot: PlotDataDto, size: IntSize): String {
    val bounds = effectiveBounds(size.width.toFloat(), size.height.toFloat())
    return with(bounds) {
        val axes = buildList {
            if (plot.xLabel.isNotBlank()) add("${plot.xLabel}: ${formatTick(xMin)} … ${formatTick(xMax)}")
            if (plot.yLabel.isNotBlank()) add("${plot.yLabel}: ${formatTick(yMin)} … ${formatTick(yMax)}")
        }
        if (axes.isEmpty()) "" else math(axes.joinToString("; "))
    }
}

// An empty solution omits its polygons. The plot's own shading belongs to the default view.
internal fun PlotDataDto.shadingAt(snapshot: PlotParamSnapshotDto?) =
    if (snapshot == null) shaded else snapshot.shaded.orEmpty()

internal fun PlotDataDto.describe(snapshot: PlotParamSnapshotDto?, strings: UiStrings): String = buildList {
    if (title.isNotBlank()) add(math(plotMathText(title)))
    if (snapshot != null) {
        if (snapshot.paramValueLabel.isNotBlank()) add(math(plotMathText(snapshot.paramValueLabel)))
        if (snapshot.regimeLabel.isNotBlank()) add(snapshot.regimeLabel)
    }
    val curves = snapshot?.segments ?: segments
    if (curves.isNotEmpty()) add("${strings.labelPrefix(strings.plotCurves)}${curves.size}")
    for (marker in snapshot?.markers ?: markers) {
        val point = marker.displayLabel(describe = true)
        add(if (marker.open) "$point, ${strings.pointExcluded}" else point)
    }
    for (interval in intervals) {
        val a = interval.leftMicros?.decimal() ?: "−∞"
        val b = interval.rightMicros?.decimal() ?: "+∞"
        add("${strings.labelPrefix(strings.plotIntervals)}${math("$a … $b")}")
    }
    for (region in shadingAt(snapshot)) {
        val left = region.polygon.minOfOrNull { it.xMicros } ?: continue
        val right = region.polygon.maxOf { it.xMicros }
        val sign = if (region.positive) "+" else "−"
        add("${strings.labelPrefix(strings.plotShading)}${math("$sign, $xLabel: ${left.decimal()} … ${right.decimal()}")}")
    }
    for (v in vectors) add(math("${plotMathText(v.label)} (0, 0) → (${v.xMicros.decimal()}, ${v.yMicros.decimal()})"))
    for (c in circles) add(math("○ (${c.cxMicros.decimal()}, ${c.cyMicros.decimal()}), r = ${c.radiusMicros.decimal()}"))
}.joinToString(". ")
