package org.rustmath.ui.math

import org.rustmath.editor.model.MathNode
import org.rustmath.editor.model.RowNode

data class LayoutRect(
    val left: Float,
    val top: Float,
    val width: Float,
    val height: Float,
) {
    val right: Float get() = left + width
    val bottom: Float get() = top + height

    fun overlaps(other: LayoutRect, epsilon: Float = 0.01f): Boolean =
        left + epsilon < other.right &&
            other.left + epsilon < right &&
            top + epsilon < other.bottom &&
            other.top + epsilon < bottom
}

data class MeasuredBox(
    val width: Float,
    val height: Float,
    val axisY: Float, // Mathematical axis from top (fraction bar / equals center)
    val childRects: List<Pair<String, LayoutRect>> = emptyList(),
)

/**
 * Pure geometric layout calculator mirroring [MathFormulaView] proportions.
 * Enables deterministic headless layout-invariant tests (zero overlaps on multi-story fractions,
 * radicals fully enclosing radicands, positive dimensions across arbitrary nesting depth).
 */
object FormulaLayoutMetrics {
    private val DEPTH_SCALES = floatArrayOf(1.0f, 0.85f, 0.74f, 0.66f, 0.60f)

    fun scaleForDepth(depth: Int): Float =
        DEPTH_SCALES[depth.coerceIn(0, DEPTH_SCALES.lastIndex)]

    fun measureRow(row: RowNode, baseFontPx: Float = 28f, depth: Int = 0): MeasuredBox {
        val scale = scaleForDepth(depth)
        val fontPx = baseFontPx * scale
        if (row.isEmpty) {
            val w = fontPx * 0.85f
            val h = fontPx * 1.25f
            return MeasuredBox(width = w, height = h, axisY = h * 0.5f)
        }

        val childBoxes = row.children.map { measureNode(it, baseFontPx, depth) }
        val maxAbove = childBoxes.maxOf { it.axisY }
        val maxBelow = childBoxes.maxOf { it.height - it.axisY }
        val totalHeight = maxAbove + maxBelow
        val gap = fontPx * 0.06f

        var x = 0f
        val rects = mutableListOf<Pair<String, LayoutRect>>()
        for ((i, box) in childBoxes.withIndex()) {
            val y = maxAbove - box.axisY
            rects.add("child_$i" to LayoutRect(x, y, box.width, box.height))
            x += box.width + if (i < childBoxes.lastIndex) gap else 0f
        }
        return MeasuredBox(width = x, height = totalHeight, axisY = maxAbove, childRects = rects)
    }

    fun measureNode(node: MathNode, baseFontPx: Float = 28f, depth: Int = 0): MeasuredBox {
        val scale = scaleForDepth(depth)
        val fontPx = baseFontPx * scale
        val nextDepth = (depth + 1).coerceAtMost(DEPTH_SCALES.lastIndex)

        return when (node) {
            is MathNode.Token -> {
                val w = (node.text.length * fontPx * 0.62f).coerceAtLeast(fontPx * 0.5f)
                val h = fontPx * 1.25f
                MeasuredBox(width = w, height = h, axisY = h * 0.5f)
            }

            is MathNode.Fraction -> {
                val numBox = measureRow(node.num, baseFontPx, nextDepth)
                val denBox = measureRow(node.den, baseFontPx, nextDepth)
                val barThickness = (fontPx * 0.065f).coerceAtLeast(1.5f)
                val vPad = (fontPx * 0.14f).coerceAtLeast(3f)
                val hPad = (fontPx * 0.25f).coerceAtLeast(6f)
                val contentW = maxOf(numBox.width, denBox.width) + hPad * 2f

                val numTop = 0f
                val barTop = numBox.height + vPad
                val denTop = barTop + barThickness + vPad
                val totalH = denTop + denBox.height

                val numRect = LayoutRect((contentW - numBox.width) / 2f, numTop, numBox.width, numBox.height)
                val barRect = LayoutRect(0f, barTop, contentW, barThickness)
                val denRect = LayoutRect((contentW - denBox.width) / 2f, denTop, denBox.width, denBox.height)

                MeasuredBox(
                    width = contentW,
                    height = totalH,
                    axisY = barTop + barThickness / 2f,
                    childRects = listOf("num" to numRect, "bar" to barRect, "den" to denRect),
                )
            }

            is MathNode.Power -> {
                val baseBox = measureRow(node.base, baseFontPx, depth)
                val expBox = measureRow(node.exp, baseFontPx, nextDepth)
                val raise = expBox.height * 0.55f
                val totalH = maxOf(baseBox.height, raise + baseBox.height * 0.45f + expBox.height * 0.45f)
                val baseTop = totalH - baseBox.height
                val expTop = 0f
                val baseRect = LayoutRect(0f, baseTop, baseBox.width, baseBox.height)
                val expRect = LayoutRect(baseBox.width + 2f, expTop, expBox.width, expBox.height)
                MeasuredBox(
                    width = baseBox.width + 2f + expBox.width,
                    height = totalH,
                    axisY = baseTop + baseBox.axisY,
                    childRects = listOf("base" to baseRect, "exp" to expRect),
                )
            }

            is MathNode.Sqrt -> {
                val radBox = measureRow(node.radicand, baseFontPx, depth)
                val hookW = (fontPx * 0.55f).coerceAtLeast(12f)
                val barH = (fontPx * 0.06f).coerceAtLeast(1.5f)
                val topPad = (fontPx * 0.14f).coerceAtLeast(3f)
                val totalW = hookW + radBox.width + 4f
                val totalH = barH + topPad + radBox.height
                val barRect = LayoutRect(hookW, 0f, radBox.width + 4f, barH)
                val radRect = LayoutRect(hookW + 2f, barH + topPad, radBox.width, radBox.height)
                MeasuredBox(
                    width = totalW,
                    height = totalH,
                    axisY = barH + topPad + radBox.axisY,
                    childRects = listOf("overbar" to barRect, "radicand" to radRect),
                )
            }

            is MathNode.NthRoot -> {
                val degBox = measureRow(node.degree, baseFontPx, nextDepth)
                val radBox = measureRow(node.radicand, baseFontPx, depth)
                val hookW = maxOf(fontPx * 0.55f, degBox.width * 0.85f + 6f)
                val barH = (fontPx * 0.06f).coerceAtLeast(1.5f)
                val topPad = (fontPx * 0.14f).coerceAtLeast(3f)
                val radTop = maxOf(barH + topPad, degBox.height * 0.35f)
                val totalW = hookW + radBox.width + 4f
                val totalH = radTop + radBox.height
                val degRect = LayoutRect(0f, 0f, degBox.width, degBox.height)
                val barRect = LayoutRect(hookW, radTop - topPad - barH, radBox.width + 4f, barH)
                val radRect = LayoutRect(hookW + 2f, radTop, radBox.width, radBox.height)
                MeasuredBox(
                    width = totalW,
                    height = totalH,
                    axisY = radTop + radBox.axisY,
                    childRects = listOf("degree" to degRect, "overbar" to barRect, "radicand" to radRect),
                )
            }

            is MathNode.Abs, is MathNode.Parens -> {
                val inner = measureRow(node.slotAt(0), baseFontPx, depth)
                val delimW = (fontPx * 0.32f).coerceAtLeast(6f)
                MeasuredBox(
                    width = inner.width + delimW * 2f,
                    height = inner.height,
                    axisY = inner.axisY,
                    childRects = listOf("inner" to LayoutRect(delimW, 0f, inner.width, inner.height)),
                )
            }

            is MathNode.FuncCall -> {
                val nameW = node.name.length * fontPx * 0.58f
                val argBoxes = node.args.map { measureRow(it, baseFontPx, depth) }
                val totalArgsW = argBoxes.sumOf { it.width.toDouble() }.toFloat() + (argBoxes.size - 1).coerceAtLeast(0) * fontPx * 0.35f
                val maxH = argBoxes.maxOfOrNull { it.height } ?: (fontPx * 1.25f)
                val maxAxis = argBoxes.maxOfOrNull { it.axisY } ?: (maxH * 0.5f)
                MeasuredBox(width = nameW + totalArgsW + fontPx * 0.6f, height = maxH, axisY = maxAxis)
            }

            is MathNode.SystemNode -> {
                val rowBoxes = node.rows.map { measureRow(it, baseFontPx, nextDepth) }
                val braceW = (fontPx * 0.55f).coerceAtLeast(12f)
                val rowGap = (fontPx * 0.22f).coerceAtLeast(4f)
                var y = 0f
                val rects = mutableListOf<Pair<String, LayoutRect>>()
                for ((i, rb) in rowBoxes.withIndex()) {
                    rects.add("row_$i" to LayoutRect(braceW, y, rb.width, rb.height))
                    y += rb.height + if (i < rowBoxes.lastIndex) rowGap else 0f
                }
                val maxW = rowBoxes.maxOfOrNull { it.width } ?: fontPx
                MeasuredBox(width = braceW + maxW, height = y, axisY = y / 2f, childRects = rects)
            }

            is MathNode.DerivNode, is MathNode.LimitNode, is MathNode.IntegralNode -> {
                val primary = measureRow(node.slotAt(node.primarySlotIndex), baseFontPx, depth)
                MeasuredBox(
                    width = primary.width + fontPx * 2.2f,
                    height = maxOf(primary.height, fontPx * 1.6f),
                    axisY = maxOf(primary.axisY, fontPx * 0.8f),
                )
            }
        }
    }
}
