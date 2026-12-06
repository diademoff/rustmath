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
 * Pure headless geometric layout approximation used for fast non-Compose layout-invariant checks
 * and shared depth/script font scaling rules (`scaleFor`).
 */
object FormulaLayoutMetrics {
    private val DEPTH_SCALES = floatArrayOf(1.0f, 0.85f, 0.74f, 0.66f, 0.60f)
    private val SCRIPT_MULTIPLIERS = floatArrayOf(1.0f, 0.70f, 0.55f, 0.48f, 0.45f)
    private const val MIN_COMBINED_SCALE = 0.42f

    /**
     * Combined font scale separating structural fraction/system nesting [depth] from
     * superscript/subscript [scriptLevel]. The 12.sp readability floor is applied later in [fontSizeFor].
     */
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
            is MathNode.Power -> measurePower(node, baseFontPx, depth, scriptLevel, nextScript)
            is MathNode.Sqrt -> measureSqrt(node, baseFontPx, fontPx, depth, scriptLevel)
            is MathNode.NthRoot -> measureNthRoot(node, baseFontPx, fontPx, depth, scriptLevel, nextScript)

            is MathNode.Abs, is MathNode.Parens -> {
                val inner = measureRow(node.slotAt(0), baseFontPx, depth, scriptLevel)
                val delimW = (fontPx * 0.32f).coerceAtLeast(6f)
                MeasuredBox(
                    width = inner.width + delimW * 2f,
                    height = inner.height,
                    axisY = inner.axisY,
                    childRects = listOf("inner" to LayoutRect(delimW, 0f, inner.width, inner.height)),
                )
            }

            is MathNode.FuncCall -> measureFuncCall(node, baseFontPx, fontPx, depth, scriptLevel, nextScript)
            is MathNode.SystemNode -> measureSystem(node, baseFontPx, fontPx, nextDepth, scriptLevel)

            is MathNode.DerivNode, is MathNode.LimitNode, is MathNode.IntegralNode -> {
                val primary = measureRow(node.slotAt(node.primarySlotIndex), baseFontPx, depth, scriptLevel)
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

    private fun measurePower(
        node: MathNode.Power,
        baseFontPx: Float,
        depth: Int,
        scriptLevel: Int,
        nextScript: Int,
    ): MeasuredBox {
        val baseBox = measureRow(node.base, baseFontPx, depth, scriptLevel)
        val expBox = measureRow(node.exp, baseFontPx, depth, nextScript)
        val raise = expBox.height * 0.55f
        val totalH = maxOf(baseBox.height, raise + baseBox.height * 0.45f + expBox.height * 0.45f)
        val baseTop = totalH - baseBox.height
        return MeasuredBox(
            width = baseBox.width + 2f + expBox.width,
            height = totalH,
            axisY = baseTop + baseBox.axisY,
            childRects = listOf(
                "base" to LayoutRect(0f, baseTop, baseBox.width, baseBox.height),
                "exp" to LayoutRect(baseBox.width + 2f, 0f, expBox.width, expBox.height),
            ),
        )
    }

    private fun measureSqrt(
        node: MathNode.Sqrt,
        baseFontPx: Float,
        fontPx: Float,
        depth: Int,
        scriptLevel: Int,
    ): MeasuredBox {
        val radBox = measureRow(node.radicand, baseFontPx, depth, scriptLevel)
        val hookW = (fontPx * 0.55f).coerceAtLeast(12f)
        val barH = (fontPx * 0.06f).coerceAtLeast(1.5f)
        val topPad = (fontPx * 0.14f).coerceAtLeast(3f)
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

    private fun measureNthRoot(
        node: MathNode.NthRoot,
        baseFontPx: Float,
        fontPx: Float,
        depth: Int,
        scriptLevel: Int,
        nextScript: Int,
    ): MeasuredBox {
        val degBox = measureRow(node.degree, baseFontPx, depth, nextScript)
        val radBox = measureRow(node.radicand, baseFontPx, depth, scriptLevel)
        val hookW = maxOf(fontPx * 0.55f, degBox.width * 0.85f + 6f)
        val barH = (fontPx * 0.06f).coerceAtLeast(1.5f)
        val topPad = (fontPx * 0.14f).coerceAtLeast(3f)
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

    private fun measureFuncCall(
        node: MathNode.FuncCall,
        baseFontPx: Float,
        fontPx: Float,
        depth: Int,
        scriptLevel: Int,
        nextScript: Int,
    ): MeasuredBox {
        val nameW = node.name.length * fontPx * 0.58f
        val argBoxes = node.args.mapIndexed { idx, arg ->
            val isLogBase = node.name == "log" && node.args.size == 2 && idx == 0
            measureRow(arg, baseFontPx, depth, if (isLogBase) nextScript else scriptLevel)
        }
        val totalArgsW = argBoxes.sumOf { it.width.toDouble() }.toFloat() +
            (argBoxes.size - 1).coerceAtLeast(0) * fontPx * 0.35f
        val maxH = argBoxes.maxOfOrNull { it.height } ?: (fontPx * 1.25f)
        val maxAxis = argBoxes.maxOfOrNull { it.axisY } ?: (maxH * 0.5f)
        return MeasuredBox(width = nameW + totalArgsW + fontPx * 0.6f, height = maxH, axisY = maxAxis)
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
