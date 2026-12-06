package org.rustmath.ui.math

import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.padding
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.runtime.remember
import androidx.compose.ui.Modifier
import androidx.compose.ui.draw.drawBehind
import androidx.compose.ui.geometry.Offset
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.graphics.Path
import androidx.compose.ui.graphics.PathEffect
import androidx.compose.ui.graphics.StrokeCap
import androidx.compose.ui.graphics.StrokeJoin
import androidx.compose.ui.graphics.drawscope.Stroke
import androidx.compose.ui.layout.Layout
import androidx.compose.ui.layout.MeasurePolicy
import androidx.compose.ui.text.font.FontWeight
import androidx.compose.ui.unit.TextUnit
import androidx.compose.ui.unit.dp
import androidx.compose.ui.unit.sp
import org.rustmath.model.MatrixDelimDto
import org.rustmath.model.StackDelimDto

/**
 * Read-only aligned grid with square brackets, determinant bars, or a dashed augmentation
 * separator placed after [augmentedCol] leading columns (`[A | b]` with `augmentedCol = 2`).
 */
@Composable
internal fun MatrixDelimitedGrid(
    rowCount: Int,
    colCount: Int,
    delim: MatrixDelimDto,
    augmentedCol: Int?,
    strokeColor: Color,
    content: @Composable () -> Unit,
) {
    val rows = rowCount.coerceAtLeast(0)
    val cols = colCount.coerceAtLeast(0)
    val padX = if (delim == MatrixDelimDto.BAR) 7.dp else 9.dp
    val lineX = remember(rows, cols) { floatArrayOf(-1f) }

    val policy = remember(rows, cols, padX, augmentedCol, lineX) {
        MeasurePolicy { measurables, constraints ->
            val loose = constraints.copy(minWidth = 0, minHeight = 0)
            val cells = measurables.map { it.measure(loose) }
            val colGap = 10.dp.roundToPx()
            val rowGap = 6.dp.roundToPx()
            val augGap = 8.dp.roundToPx()
            val sidePad = padX.roundToPx()
            val padY = 4.dp.roundToPx()
            val augCol = if (augmentedCol != null && augmentedCol in 1 until cols) augmentedCol else 0
            val hasAug = augCol > 0

            val colWidths = IntArray(cols)
            val rowHeights = IntArray(rows)
            for (r in 0 until rows) {
                for (c in 0 until cols) {
                    val p = cells.getOrNull(r * cols + c) ?: continue
                    colWidths[c] = maxOf(colWidths[c], p.width)
                    rowHeights[r] = maxOf(rowHeights[r], p.height)
                }
            }

            val gridW = colWidths.sum() + (cols - 1).coerceAtLeast(0) * colGap + if (hasAug) augGap else 0
            val gridH = rowHeights.sum() + (rows - 1).coerceAtLeast(0) * rowGap
            val totalW = gridW + sidePad * 2
            val totalH = gridH + padY * 2
            lineX[0] = if (hasAug) {
                sidePad + colWidths.take(augCol).sum() + (augCol - 1) * colGap + (colGap + augGap) / 2f
            } else {
                -1f
            }

            layout(totalW, totalH, alignmentLines = mapOf(MathAxis to totalH / 2)) {
                var y = padY
                for (r in 0 until rows) {
                    var x = sidePad
                    for (c in 0 until cols) {
                        val p = cells.getOrNull(r * cols + c)
                        if (p != null) {
                            val cellX = x + (colWidths[c] - p.width) / 2
                            val cellY = y + (rowHeights[r] - p.height) / 2
                            p.placeRelative(cellX, cellY)
                        }
                        x += colWidths[c] + colGap
                        if (hasAug && c == augCol - 1) x += augGap
                    }
                    y += rowHeights[r] + rowGap
                }
            }
        }
    }

    Layout(content = content, modifier = Modifier.drawBehind {
        val inset = 2.dp.toPx()
        val w = size.width
        val h = size.height
        if (delim == MatrixDelimDto.BAR) {
            val stroke = 1.4.dp.toPx()
            drawLine(strokeColor, Offset(inset, 1f), Offset(inset, h - 1f), stroke, StrokeCap.Round)
            drawLine(strokeColor, Offset(w - inset, 1f), Offset(w - inset, h - 1f), stroke, StrokeCap.Round)
        } else {
            drawSquareBrackets(strokeColor)
        }
        if (lineX[0] >= 0f) {
            drawLine(
                color = strokeColor.copy(alpha = 0.75f),
                start = Offset(lineX[0], 1f),
                end = Offset(lineX[0], h - 1f),
                strokeWidth = 1.1.dp.toPx(),
                pathEffect = PathEffect.dashPathEffect(floatArrayOf(4f, 4f)),
            )
        }
    }, measurePolicy = policy)
}

private fun androidx.compose.ui.graphics.drawscope.DrawScope.drawSquareBrackets(strokeColor: Color) {
    val stroke = 1.7.dp.toPx()
    val hook = 5.dp.toPx()
    val inset = 2.dp.toPx()
    val w = size.width
    val h = size.height
    drawLine(strokeColor, Offset(inset, inset), Offset(inset, h - inset), stroke, StrokeCap.Round)
    drawLine(strokeColor, Offset(inset, inset), Offset(inset + hook, inset), stroke, StrokeCap.Round)
    drawLine(strokeColor, Offset(inset, h - inset), Offset(inset + hook, h - inset), stroke, StrokeCap.Round)
    drawLine(strokeColor, Offset(w - inset, inset), Offset(w - inset, h - inset), stroke, StrokeCap.Round)
    drawLine(strokeColor, Offset(w - inset - hook, inset), Offset(w - inset, inset), stroke, StrokeCap.Round)
    drawLine(strokeColor, Offset(w - inset - hook, h - inset), Offset(w - inset, h - inset), stroke, StrokeCap.Round)
}

/** Vertical stack with a left brace, a left square bracket, or no delimiter. */
@Composable
internal fun SystemDelimitedStack(
    delim: StackDelimDto,
    strokeColor: Color,
    content: @Composable () -> Unit,
) {
    val leftPad = when (delim) {
        StackDelimDto.BRACE -> 15.dp
        StackDelimDto.BRACKET -> 12.dp
        StackDelimDto.NONE -> 0.dp
    }
    val policy = remember(leftPad) {
        MeasurePolicy { measurables, constraints ->
            val child = measurables.first().measure(constraints.copy(minWidth = 0, minHeight = 0))
            val padL = leftPad.roundToPx()
            val padY = 2.dp.roundToPx()
            val totalH = child.height + padY * 2
            layout(child.width + padL, totalH, alignmentLines = mapOf(MathAxis to totalH / 2)) {
                child.placeRelative(padL, padY)
            }
        }
    }

    Layout(content = content, modifier = Modifier.drawBehind {
        val h = size.height
        when (delim) {
            StackDelimDto.BRACE -> {
                val w = 12.dp.toPx()
                val mid = h / 2f
                val path = Path().apply {
                    moveTo(w, 2f)
                    cubicTo(w * 0.3f, 2f, w * 0.55f, mid - 6f, 2f, mid)
                    cubicTo(w * 0.55f, mid + 6f, w * 0.3f, h - 2f, w, h - 2f)
                }
                drawPath(path, strokeColor, style = Stroke(1.8.dp.toPx(), cap = StrokeCap.Round, join = StrokeJoin.Round))
            }

            StackDelimDto.BRACKET -> {
                val stroke = 1.6.dp.toPx()
                val x = 3.dp.toPx()
                val hook = 4.dp.toPx()
                drawLine(strokeColor, Offset(x, 1f), Offset(x, h - 1f), stroke, StrokeCap.Round)
                drawLine(strokeColor, Offset(x, 1f), Offset(x + hook, 1f), stroke, StrokeCap.Round)
                drawLine(strokeColor, Offset(x, h - 1f), Offset(x + hook, h - 1f), stroke, StrokeCap.Round)
            }

            StackDelimDto.NONE -> Unit
        }
    }, measurePolicy = policy)
}

/** Function head text with optional subscript/superscript content (for example `log_b` or `sin²`). */
@Composable
internal fun HeadWithSubscriptLayout(
    baseText: String,
    fontSize: TextUnit,
    subSize: TextUnit,
    textColor: Color,
    subscriptContent: (@Composable () -> Unit)? = null,
    superscriptContent: (@Composable () -> Unit)? = null,
) {
    MathAxisRowLayout {
        Text(
            text = baseText,
            color = textColor,
            fontSize = fontSize,
            lineHeight = (fontSize.value * 1.25f).sp,
            fontWeight = FontWeight.Medium,
        )
        if (subscriptContent != null && superscriptContent != null) {
            Column(verticalArrangement = Arrangement.spacedBy(1.dp)) {
                superscriptContent()
                subscriptContent()
            }
        } else {
            subscriptContent?.let {
                Box(modifier = Modifier.padding(top = (fontSize.value * 0.35f).dp, end = 1.dp)) { it() }
            }
            superscriptContent?.let {
                Box(modifier = Modifier.padding(bottom = (fontSize.value * 0.35f).dp)) { it() }
            }
        }
    }
}
