package org.rustmath.ui.math

import androidx.compose.foundation.Canvas
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.size
import androidx.compose.runtime.Composable
import androidx.compose.runtime.remember
import androidx.compose.ui.Modifier
import androidx.compose.ui.geometry.Offset
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.graphics.Path
import androidx.compose.ui.graphics.StrokeCap
import androidx.compose.ui.graphics.StrokeJoin
import androidx.compose.ui.graphics.drawscope.DrawScope
import androidx.compose.ui.graphics.drawscope.Fill
import androidx.compose.ui.graphics.drawscope.Stroke
import androidx.compose.ui.layout.Layout
import androidx.compose.ui.layout.MeasurePolicy
import androidx.compose.ui.unit.Dp
import androidx.compose.ui.unit.dp
import kotlin.math.roundToInt

/**
 * Draws an authentic TeX-style tapered crescent parenthesis filled between two cubic Beziers,
 * giving a thicker optical belly and gracefully narrowed tips at any stretched height.
 */
internal fun DrawScope.drawTexParen(
    isOpen: Boolean,
    color: Color,
    leftX: Float = 0f,
    widthPx: Float = size.width,
    heightPx: Float = size.height,
) {
    val padY = 1.dp.toPx()
    val top = padY
    val bottom = (heightPx - padY).coerceAtLeast(top + 4f)
    val span = bottom - top
    val belly = (widthPx * 0.22f).coerceIn(1.3.dp.toPx(), 2.3.dp.toPx())
    val tipW = (belly * 0.42f).coerceAtLeast(0.65.dp.toPx())
    val inset = 1.dp.toPx()

    val path = Path().apply {
        if (isOpen) {
            val outerTipX = leftX + widthPx - inset
            val outerMidX = leftX + inset
            val innerMidX = outerMidX + belly
            moveTo(outerTipX, top)
            cubicTo(
                outerMidX, top + span * 0.22f,
                outerMidX, bottom - span * 0.22f,
                outerTipX, bottom,
            )
            lineTo(outerTipX - tipW, bottom)
            cubicTo(
                innerMidX, bottom - span * 0.23f,
                innerMidX, top + span * 0.23f,
                outerTipX - tipW, top,
            )
            close()
        } else {
            val outerTipX = leftX + inset
            val outerMidX = leftX + widthPx - inset
            val innerMidX = outerMidX - belly
            moveTo(outerTipX, top)
            cubicTo(
                outerMidX, top + span * 0.22f,
                outerMidX, bottom - span * 0.22f,
                outerTipX, bottom,
            )
            lineTo(outerTipX + tipW, bottom)
            cubicTo(
                innerMidX, bottom - span * 0.23f,
                innerMidX, top + span * 0.23f,
                outerTipX + tipW, top,
            )
            close()
        }
    }
    drawPath(path, color = color, style = Fill)
}

/**
 * Draws a TeX-proportioned left curly brace `{` with a crisp center cusp and tapered stems.
 */
internal fun DrawScope.drawTexLeftBrace(color: Color, widthPx: Float = 13.dp.toPx()) {
    val h = size.height
    val mid = h * 0.5f
    val padY = 1.5.dp.toPx()
    val rightX = widthPx - 1.dp.toPx()
    val stemX = widthPx * 0.48f
    val cuspX = 1.2.dp.toPx()
    val thick = 1.7.dp.toPx()
    val curve = (h * 0.14f).coerceIn(5.dp.toPx(), 13.dp.toPx())

    val path = Path().apply {
        moveTo(rightX, padY)
        cubicTo(stemX, padY, stemX, padY + curve * 0.45f, stemX, padY + curve)
        lineTo(stemX, mid - curve)
        cubicTo(stemX, mid - curve * 0.35f, stemX - 1.dp.toPx(), mid - 1.dp.toPx(), cuspX, mid)
        cubicTo(stemX - 1.dp.toPx(), mid + 1.dp.toPx(), stemX, mid + curve * 0.35f, stemX, mid + curve)
        lineTo(stemX, h - padY - curve)
        cubicTo(stemX, h - padY - curve * 0.45f, stemX, h - padY, rightX, h - padY)
    }
    drawPath(path, color = color, style = Stroke(thick, cap = StrokeCap.Round, join = StrokeJoin.Round))
}

/**
 * Draws a TeX-proportioned radical symbol: crisp serif up-tick, slightly weighted downstroke,
 * sharp lower vertex, slender climb, and flat-capped horizontal vinculum bar.
 */
internal fun DrawScope.drawTexRadical(color: Color, strokePx: Float, hookW: Float) {
    val h = size.height
    val topY = strokePx * 0.7f
    val bottomY = h - strokePx * 0.7f
    val tickX = hookW * 0.08f
    val peakX = hookW * 0.29f
    val valleyX = hookW * 0.56f
    val topJoinX = hookW * 0.96f

    // Hairline entry tick.
    val tickPath = Path().apply {
        moveTo(tickX, h * 0.58f)
        lineTo(peakX, h * 0.50f)
    }
    drawPath(tickPath, color, style = Stroke(strokePx * 0.85f, cap = StrokeCap.Round))

    // Weighted TeX downward stroke (the classic optical anchor of a square-root glyph).
    val downStroke = Path().apply {
        val halfThick = strokePx * 0.78f
        moveTo(peakX - halfThick * 0.4f, h * 0.50f)
        lineTo(peakX + halfThick * 0.6f, h * 0.49f)
        lineTo(valleyX + halfThick * 0.35f, bottomY)
        lineTo(valleyX - halfThick * 0.35f, bottomY)
        close()
    }
    drawPath(downStroke, color, style = Fill)

    // Climb + crisp flat vinculum overbar.
    val barPath = Path().apply {
        moveTo(valleyX, bottomY)
        lineTo(topJoinX, topY)
        lineTo(size.width, topY)
    }
    drawPath(
        barPath,
        color,
        style = Stroke(strokePx, cap = StrokeCap.Butt, join = StrokeJoin.Miter, miter = 4f),
    )
}

/**
 * Crisp vector TeX integral sign `∫` with smooth slanted stem, hooks, and classic terminal bulbs,
 * exporting its vertical center as [MathAxis].
 */
@Composable
internal fun TexIntegralGlyph(
    color: Color,
    heightDp: Dp,
    scale: Float,
    modifier: Modifier = Modifier,
) {
    val widthDp = (heightDp.value * 0.42f).coerceIn(13f, 26f).dp
    val strokeDp = (1.5f * scale).coerceIn(1.1f, 2.2f).dp
    Canvas(modifier = modifier.size(width = widthDp, height = heightDp)) {
        val w = size.width
        val h = size.height
        val s = strokeDp.toPx()
        val bulbR = (s * 0.95f).coerceAtLeast(1.4.dp.toPx())
        val topX = w * 0.80f
        val topY = bulbR + 1.dp.toPx()
        val botX = w * 0.20f
        val botY = h - bulbR - 1.dp.toPx()

        val curve = Path().apply {
            moveTo(topX, topY)
            cubicTo(w * 0.42f, topY - s * 0.4f, w * 0.56f, h * 0.28f, w * 0.50f, h * 0.50f)
            cubicTo(w * 0.44f, h * 0.72f, w * 0.58f, botY + s * 0.4f, botX, botY)
        }
        drawPath(curve, color = color, style = Stroke(s * 1.15f, cap = StrokeCap.Round))
        drawCircle(color = color, radius = bulbR, center = Offset(topX, topY + bulbR * 0.15f))
        drawCircle(color = color, radius = bulbR, center = Offset(botX, botY - bulbR * 0.15f))
    }
}

/**
 * TeX script attachment layout placing [superscript] at the top-right and [subscript] at the
 * bottom-right of [base] while exporting [base]'s exact [MathAxis].
 */
@Composable
internal fun ScriptAttachLayout(
    modifier: Modifier = Modifier,
    superscript: (@Composable () -> Unit)? = null,
    subscript: (@Composable () -> Unit)? = null,
    base: @Composable () -> Unit,
) {
    val hasSup = superscript != null
    val hasSub = subscript != null
    val policy = remember(hasSup, hasSub) {
        MeasurePolicy { measurables, constraints ->
            val loose = constraints.copy(minWidth = 0, minHeight = 0)
            val baseP = measurables[0].measure(loose)
            val supP = if (hasSup) measurables[1].measure(loose) else null
            val subP = if (hasSub) measurables[if (hasSup) 2 else 1].measure(loose) else null
            val gapX = 1.dp.roundToPx()
            val minScriptGap = 2.dp.roundToPx()

            val baseAxis = baseP.mathAxisOrCenter()
            var supRelTop = supP?.let { -(it.height * 0.36f).roundToInt() } ?: 0
            var subRelTop = subP?.let { baseP.height - (it.height * 0.48f).roundToInt() } ?: baseP.height
            if (supP != null && subP != null) {
                val overlap = (supRelTop + supP.height + minScriptGap) - subRelTop
                if (overlap > 0) {
                    supRelTop -= (overlap + 1) / 2
                    subRelTop += overlap / 2
                }
            }

            val topExtent = minOf(0, supRelTop, subRelTop)
            val bottomExtent = maxOf(
                baseP.height,
                supRelTop + (supP?.height ?: 0),
                subRelTop + (subP?.height ?: 0),
            )
            val baseY = -topExtent
            val totalH = bottomExtent - topExtent
            val scriptW = maxOf(supP?.width ?: 0, subP?.width ?: 0)
            val totalW = baseP.width + if (scriptW > 0) gapX + scriptW else 0

            layout(totalW, totalH, alignmentLines = mapOf(MathAxis to baseY + baseAxis)) {
                baseP.placeRelative(0, baseY)
                supP?.placeRelative(baseP.width + gapX, baseY + supRelTop)
                subP?.placeRelative(baseP.width + gapX, baseY + subRelTop)
            }
        }
    }
    Layout(
        content = {
            Box { base() }
            if (superscript != null) Box { superscript() }
            if (subscript != null) Box { subscript() }
        },
        modifier = modifier,
        measurePolicy = policy,
    )
}

/**
 * Vertically centers [upper] above and [lower] below [operator] while exporting [operator]'s
 * exact [MathAxis] so `lim` and `Σ` sit dead-on the main formula axis.
 */
@Composable
internal fun OperatorWithLimitsLayout(
    modifier: Modifier = Modifier,
    upper: (@Composable () -> Unit)? = null,
    lower: (@Composable () -> Unit)? = null,
    operator: @Composable () -> Unit,
) {
    val hasUpper = upper != null
    val hasLower = lower != null
    val policy = remember(hasUpper, hasLower) {
        MeasurePolicy { measurables, constraints ->
            val loose = constraints.copy(minWidth = 0, minHeight = 0)
            val opP = measurables[0].measure(loose)
            val upP = if (hasUpper) measurables[1].measure(loose) else null
            val loP = if (hasLower) measurables[if (hasUpper) 2 else 1].measure(loose) else null
            val vGap = 1.dp.roundToPx()

            val width = maxOf(opP.width, upP?.width ?: 0, loP?.width ?: 0)
            val opY = if (upP != null) upP.height + vGap else 0
            val loY = opY + opP.height + if (loP != null) vGap else 0
            val height = loY + (loP?.height ?: 0)
            val axisY = opY + opP.mathAxisOrCenter()

            layout(width, height, alignmentLines = mapOf(MathAxis to axisY)) {
                upP?.placeRelative((width - upP.width) / 2, 0)
                opP.placeRelative((width - opP.width) / 2, opY)
                loP?.placeRelative((width - loP.width) / 2, loY)
            }
        }
    }
    Layout(
        content = {
            Box { operator() }
            if (upper != null) Box { upper() }
            if (lower != null) Box { lower() }
        },
        modifier = modifier,
        measurePolicy = policy,
    )
}

/**
 * Draws a full-height vertical FTC evaluation bar `|ₐᵇ` directly after [body], exporting
 * [body]'s exact [MathAxis].
 */
@Composable
internal fun EvalBarAxisLayout(
    barColor: Color,
    upper: @Composable () -> Unit,
    lower: @Composable () -> Unit,
    body: @Composable () -> Unit,
) {
    val policy = remember {
        MeasurePolicy { measurables, constraints ->
            val loose = constraints.copy(minWidth = 0, minHeight = 0)
            val bodyP = measurables[0].measure(loose)
            val upP = measurables[1].measure(loose)
            val loP = measurables[2].measure(loose)
            val barPadL = 4.dp.roundToPx()
            val barW = 2.dp.roundToPx()
            val barPadR = 3.dp.roundToPx()
            val vExtra = 3.dp.roundToPx()

            val bodyTop = maxOf(vExtra, (upP.height * 0.35f).roundToInt())
            val barH = maxOf(bodyP.height + vExtra * 2, upP.height + loP.height + 4.dp.roundToPx())
            val barTop = bodyTop + bodyP.height / 2 - barH / 2
            val minY = minOf(0, barTop)
            val shiftY = -minY
            val totalH = maxOf(bodyTop + bodyP.height, barTop + barH) + shiftY
            val boundsW = maxOf(upP.width, loP.width)
            val barX = bodyP.width + barPadL
            val barP = measurables[3].measure(
                androidx.compose.ui.unit.Constraints.fixed(width = barW, height = barH),
            )
            val totalW = barX + barW + barPadR + boundsW
            val axisY = shiftY + bodyTop + bodyP.mathAxisOrCenter()

            layout(totalW, totalH, alignmentLines = mapOf(MathAxis to axisY)) {
                bodyP.placeRelative(0, shiftY + bodyTop)
                barP.placeRelative(barX, shiftY + barTop)
                upP.placeRelative(barX + barW + barPadR, shiftY + barTop)
                loP.placeRelative(barX + barW + barPadR, shiftY + barTop + barH - loP.height)
            }
        }
    }
    Layout(
        content = {
            Box { body() }
            Box { upper() }
            Box { lower() }
            Canvas(Modifier) {
                val stroke = 1.4.dp.toPx()
                drawLine(barColor, Offset(size.width / 2f, 0f), Offset(size.width / 2f, size.height), stroke)
            }
        },
        measurePolicy = policy,
    )
}
