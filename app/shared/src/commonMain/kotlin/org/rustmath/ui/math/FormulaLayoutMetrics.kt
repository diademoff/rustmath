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
    val axisY: Float,
    val childRects: List<Pair<String, LayoutRect>> = emptyList(),
)

/**
 * Pure headless geometric layout approximation used for fast non-Compose layout-invariant checks
 * and shared depth/script font scaling rules (`scaleFor`).
 */
object FormulaLayoutMetrics {
    private val DEPTH_SCALES = floatArrayOf(1.0f, 0.85f, 0.74f, 0.66f, 0.60f)
    private val SCRIPT_MULTIPLIERS = floatArrayOf(1.0f, 0.70f, 0.55f, 0.48f, 0.45f)
    private const val MIN_COMBINED_SCALE = 0.42f

    fun scaleFor(depth: Int, scriptLevel: Int = 0): Float {
        val base = DEPTH_SCALES[depth.coerceIn(0, DEPTH_SCALES.lastIndex)]
        val script = SCRIPT_MULTIPLIERS[scriptLevel.coerceIn(0, SCRIPT_MULTIPLIERS.lastIndex)]
        return (base * script).coerceAtLeast(MIN_COMBINED_SCALE)
    }

    fun measureRow(
        row: RowNode,
        baseFontPx: Float = 28f,
        depth: Int = 0,
        scriptLevel: Int = 0,
    ): MeasuredBox {
        val fontPx = baseFontPx * scaleFor(depth, scriptLevel)
        if (row.isEmpty) {
            val w = fontPx * 0.85f
            val h = fontPx * 1.25f
            return MeasuredBox(width = w, height = h, axisY = h * 0.5f)
        }

        val childBoxes = row.children.map { measureNode(it, baseFontPx, depth, scriptLevel) }
        val topRelAxis = FloatArray(childBoxes.size) { i -> -childBoxes[i].axisY }
        for (i in row.children.indices) {
            val node = row.children[i]
            val box = childBoxes[i]
            if (node is MathNode.Sup && i > 0) {
                topRelAxis[i] = topRelAxis[i - 1] - box.height * 0.42f
            } else if (node is MathNode.Sub && i > 0) {
                topRelAxis[i] = (topRelAxis[i - 1] + childBoxes[i - 1].height) - box.height * 0.55f
            }
        }
        val maxAbove = childBoxes.indices.maxOf { i -> -topRelAxis[i] }
        val maxBelow = childBoxes.indices.maxOf { i -> topRelAxis[i] + childBoxes[i].height }
        val totalHeight = maxAbove + maxBelow
        val gap = fontPx * 0.06f

        var x = 0f
        val rects = mutableListOf<Pair<String, LayoutRect>>()
        for ((i, box) in childBoxes.withIndex()) {
            val y = maxAbove + topRelAxis[i]
            rects.add("child_$i" to LayoutRect(x, y, box.width, box.height))
            x += box.width + if (i < childBoxes.lastIndex) gap else 0f
        }
        return MeasuredBox(width = x, height = totalHeight, axisY = maxAbove, childRects = rects)
    }

    fun measureNode(
        node: MathNode,
        baseFontPx: Float = 28f,
        depth: Int = 0,
        scriptLevel: Int = 0,
    ): MeasuredBox {
        val fontPx = baseFontPx * scaleFor(depth, scriptLevel)
        val nextDepth = (depth + 1).coerceAtMost(DEPTH_SCALES.lastIndex)
        val nextScript = (scriptLevel + 1).coerceAtMost(SCRIPT_MULTIPLIERS.lastIndex)

        return when (node) {
            is MathNode.Token -> {
                val w = (node.text.length * fontPx * 0.62f).coerceAtLeast(fontPx * 0.5f)
                val h = fontPx * 1.25f
                MeasuredBox(width = w, height = h, axisY = h * 0.5f)
            }

            is MathNode.Fraction -> measureFraction(node, baseFontPx, fontPx, nextDepth, scriptLevel)
            is MathNode.MixedFraction -> {
                val wholeBox = measureRow(node.whole, baseFontPx, depth, scriptLevel)
                val fracBox = measureFraction(MathNode.Fraction(node.num, node.den), baseFontPx, fontPx, nextDepth, scriptLevel)
                val gap = fontPx * 0.10f
                val maxAbove = maxOf(wholeBox.axisY, fracBox.axisY)
                val maxBelow = maxOf(wholeBox.height - wholeBox.axisY, fracBox.height - fracBox.axisY)
                MeasuredBox(
                    width = wholeBox.width + gap + fracBox.width,
                    height = maxAbove + maxBelow,
                    axisY = maxAbove,
                )
            }
            is MathNode.Sup -> measureRow(node.exp, baseFontPx, depth, nextScript)
            is MathNode.Sub -> measureRow(node.sub, baseFontPx, depth, nextScript)
            is MathNode.Root -> measureRoot(node, baseFontPx, fontPx, depth, scriptLevel, nextScript)

            is MathNode.Abs -> {
                val inner = measureRow(node.inner, baseFontPx, depth, scriptLevel)
                val delimW = (fontPx * 0.32f).coerceAtLeast(6f)
                MeasuredBox(
                    width = inner.width + delimW * 2f,
                    height = inner.height,
                    axisY = inner.axisY,
                    childRects = listOf("inner" to LayoutRect(delimW, 0f, inner.width, inner.height)),
                )
            }

            is MathNode.Binom -> measureBinom(node, baseFontPx, fontPx, depth, nextScript)
            is MathNode.MatrixNode -> measureMatrix(node, baseFontPx, fontPx, nextDepth, scriptLevel)
            is MathNode.FuncHead -> {
                val w = (node.name.length * fontPx * 0.58f).coerceAtLeast(fontPx)
                val h = fontPx * 1.25f
                MeasuredBox(width = w, height = h, axisY = h * 0.5f)
            }

            is MathNode.DerivHead -> {
                val varBox = measureRow(node.variable, baseFontPx, nextDepth, scriptLevel)
                val orderW = node.order?.let { measureRow(it, baseFontPx, depth, nextScript).width } ?: 0f
                val dW = fontPx * 0.65f
                val w = maxOf(dW + orderW, dW + varBox.width + orderW) + fontPx * 0.45f
                val h = fontPx * 1.8f
                MeasuredBox(width = w, height = h, axisY = h * 0.5f)
            }

            is MathNode.LimitHead -> {
                val targetBox = measureRow(node.target, baseFontPx, depth, nextScript)
                val w = maxOf(fontPx * 1.8f, targetBox.width + fontPx * 1.2f)
                val h = fontPx * 1.75f
                MeasuredBox(width = w, height = h, axisY = fontPx * 0.65f)
            }

            is MathNode.SigmaHead -> {
                val upperBox = measureRow(node.upper, baseFontPx, depth, nextScript)
                val lowerBox = measureRow(node.lower, baseFontPx, depth, nextScript)
                val w = maxOf(fontPx * 1.3f, upperBox.width, lowerBox.width + fontPx)
                val h = fontPx * 1.4f + upperBox.height + lowerBox.height
                MeasuredBox(width = w, height = h, axisY = upperBox.height + fontPx * 0.7f)
            }

            is MathNode.SystemNode -> measureSystem(node, baseFontPx, fontPx, nextDepth, scriptLevel)

            is MathNode.IntegralNode -> {
                val primary = measureRow(node.body, baseFontPx, depth, scriptLevel)
                MeasuredBox(
                    width = primary.width + fontPx * 2.2f,
                    height = maxOf(primary.height, fontPx * 1.6f),
                    axisY = maxOf(primary.axisY, fontPx * 0.8f),
                )
            }
        }
    }

    private fun measureFraction(
        node: MathNode.Fraction,
        baseFontPx: Float,
        fontPx: Float,
        nextDepth: Int,
        scriptLevel: Int,
    ): MeasuredBox {
        val numBox = measureRow(node.num, baseFontPx, nextDepth, scriptLevel)
        val denBox = measureRow(node.den, baseFontPx, nextDepth, scriptLevel)
        val barThickness = (fontPx * 0.065f).coerceAtLeast(1.5f)
        val vPad = (fontPx * 0.14f).coerceAtLeast(3f)
        val hPad = (fontPx * 0.25f).coerceAtLeast(6f)
        val contentW = maxOf(numBox.width, denBox.width) + hPad * 2f

        val barTop = numBox.height + vPad
        val denTop = barTop + barThickness + vPad
        val totalH = denTop + denBox.height

        return MeasuredBox(
            width = contentW,
            height = totalH,
            axisY = barTop + barThickness / 2f,
            childRects = listOf(
                "num" to LayoutRect((contentW - numBox.width) / 2f, 0f, numBox.width, numBox.height),
                "bar" to LayoutRect(0f, barTop, contentW, barThickness),
                "den" to LayoutRect((contentW - denBox.width) / 2f, denTop, denBox.width, denBox.height),
            ),
        )
    }

    private fun measureRoot(
        node: MathNode.Root,
        baseFontPx: Float,
        fontPx: Float,
        depth: Int,
        scriptLevel: Int,
        nextScript: Int,
    ): MeasuredBox {
        val radBox = measureRow(node.radicand, baseFontPx, depth, scriptLevel)
        val barH = (fontPx * 0.06f).coerceAtLeast(1.5f)
        val topPad = (fontPx * 0.14f).coerceAtLeast(3f)
        val deg = node.degree
        if (deg == null) {
            val hookW = (fontPx * 0.55f).coerceAtLeast(12f)
            return MeasuredBox(
                width = hookW + radBox.width + 4f,
                height = barH + topPad + radBox.height,
                axisY = barH + topPad + radBox.axisY,
                childRects = listOf(
                    "overbar" to LayoutRect(hookW, 0f, radBox.width + 4f, barH),
                    "radicand" to LayoutRect(hookW + 2f, barH + topPad, radBox.width, radBox.height),
                ),
            )
        }
        val degBox = measureRow(deg, baseFontPx, depth, nextScript)
        val hookW = maxOf(fontPx * 0.55f, degBox.width * 0.85f + 6f)
        val radTop = maxOf(barH + topPad, degBox.height * 0.35f)
        return MeasuredBox(
            width = hookW + radBox.width + 4f,
            height = radTop + radBox.height,
            axisY = radTop + radBox.axisY,
            childRects = listOf(
                "degree" to LayoutRect(0f, 0f, degBox.width, degBox.height),
                "overbar" to LayoutRect(hookW, radTop - topPad - barH, radBox.width + 4f, barH),
                "radicand" to LayoutRect(hookW + 2f, radTop, radBox.width, radBox.height),
            ),
        )
    }

    private fun measureBinom(
        node: MathNode.Binom,
        baseFontPx: Float,
        fontPx: Float,
        depth: Int,
        nextScript: Int,
    ): MeasuredBox {
        val nBox = measureRow(node.n, baseFontPx, depth, nextScript)
        val kBox = measureRow(node.k, baseFontPx, depth, nextScript)
        val letterW = fontPx * 0.75f
        val stackH = nBox.height + kBox.height + 2f
        val totalH = maxOf(fontPx * 1.25f, stackH)
        return MeasuredBox(width = letterW + maxOf(nBox.width, kBox.width) + 4f, height = totalH, axisY = totalH * 0.5f)
    }

    private fun measureMatrix(
        node: MathNode.MatrixNode,
        baseFontPx: Float,
        fontPx: Float,
        nextDepth: Int,
        scriptLevel: Int,
    ): MeasuredBox {
        val colGap = (fontPx * 0.35f).coerceAtLeast(8f)
        val rowGap = (fontPx * 0.22f).coerceAtLeast(4f)
        val bracketW = (fontPx * 0.35f).coerceAtLeast(8f)
        val boxes = node.rows.map { r -> r.map { measureRow(it, baseFontPx, nextDepth, scriptLevel) } }
        val colW = FloatArray(node.colCount) { c -> boxes.maxOf { it[c].width } }
        val rowH = FloatArray(node.rowCount) { r -> boxes[r].maxOf { it.height } }
        val rects = mutableListOf<Pair<String, LayoutRect>>()
        var y = 0f
        for (r in 0 until node.rowCount) {
            var x = bracketW
            for (c in 0 until node.colCount) {
                val b = boxes[r][c]
                rects.add("cell_${r}_$c" to LayoutRect(x, y, b.width, b.height))
                x += colW[c] + colGap
            }
            y += rowH[r] + if (r < node.rowCount - 1) rowGap else 0f
        }
        val totalW = bracketW * 2f + colW.sum() + (node.colCount - 1).coerceAtLeast(0) * colGap
        return MeasuredBox(width = totalW, height = y, axisY = y * 0.5f, childRects = rects)
    }

    private fun measureSystem(
        node: MathNode.SystemNode,
        baseFontPx: Float,
        fontPx: Float,
        nextDepth: Int,
        scriptLevel: Int,
    ): MeasuredBox {
        val rowBoxes = node.rows.map { measureRow(it, baseFontPx, nextDepth, scriptLevel) }
        val braceW = (fontPx * 0.55f).coerceAtLeast(12f)
        val rowGap = (fontPx * 0.22f).coerceAtLeast(4f)
        var y = 0f
        val rects = mutableListOf<Pair<String, LayoutRect>>()
        for ((i, rb) in rowBoxes.withIndex()) {
            rects.add("row_$i" to LayoutRect(braceW, y, rb.width, rb.height))
            y += rb.height + if (i < rowBoxes.lastIndex) rowGap else 0f
        }
        val maxW = rowBoxes.maxOfOrNull { it.width } ?: fontPx
        return MeasuredBox(width = braceW + maxW, height = y, axisY = y / 2f, childRects = rects)
    }
}
