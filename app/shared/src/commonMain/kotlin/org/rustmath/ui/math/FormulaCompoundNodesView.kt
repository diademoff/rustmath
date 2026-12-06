package org.rustmath.ui.math

import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.Row
import androidx.compose.foundation.layout.Spacer
import androidx.compose.foundation.layout.height
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.width
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.runtime.remember
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.draw.drawBehind
import androidx.compose.ui.geometry.Offset
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.graphics.Path
import androidx.compose.ui.graphics.StrokeCap
import androidx.compose.ui.graphics.StrokeJoin
import androidx.compose.ui.graphics.drawscope.DrawScope
import androidx.compose.ui.graphics.drawscope.Stroke
import androidx.compose.ui.layout.Layout
import androidx.compose.ui.layout.MeasurePolicy
import androidx.compose.ui.text.font.FontFamily
import androidx.compose.ui.text.font.FontStyle
import androidx.compose.ui.text.font.FontWeight
import androidx.compose.ui.unit.TextUnit
import androidx.compose.ui.unit.dp
import androidx.compose.ui.unit.sp
import org.rustmath.editor.model.LimitDirection
import org.rustmath.editor.model.MathNode
import org.rustmath.editor.model.SlotPath
import kotlin.math.roundToInt

private fun TextUnit.mathLineHeight(): TextUnit = (value * 1.2f).sp

private val PowerMeasurePolicy = MeasurePolicy { measurables, constraints ->
    val cc = constraints.copy(minWidth = 0, minHeight = 0)
    val baseP = measurables[0].measure(cc)
    val expP = measurables[1].measure(cc)
    val baseAxis = baseP.mathAxisOrCenter()
    val raisePx = (expP.height * 0.55f).roundToInt()
    val baseTop = (raisePx - (baseP.height * 0.22f).roundToInt()).coerceAtLeast(0)
    val width = baseP.width + expP.width + 2
    val height = maxOf(baseTop + baseP.height, expP.height)
    layout(width, height, alignmentLines = mapOf(MathAxis to baseTop + baseAxis)) {
        baseP.placeRelative(0, baseTop)
        expP.placeRelative(baseP.width + 2, 0)
    }
}

@Composable
internal fun PowerNodeView(
    node: MathNode.Power,
    parentPath: SlotPath,
    nodeIndex: Int,
    depth: Int,
    scriptLevel: Int,
    nodeTag: String,
    ctx: FormulaRenderContext,
) {
    val needsBaseParens = node.base.size == 1 && (
        node.base.children[0] is MathNode.Fraction ||
            node.base.children[0] is MathNode.Sqrt ||
            node.base.children[0] is MathNode.NthRoot
        )
    Layout(
        content = {
            if (needsBaseParens) {
                DelimitedBox(strokeColor = ctx.textColor, isAbs = false) {
                    MathRowView(node.base, parentPath.child(nodeIndex, 0), depth, ctx, scriptLevel = scriptLevel)
                }
            } else {
                MathRowView(node.base, parentPath.child(nodeIndex, 0), depth, ctx, scriptLevel = scriptLevel)
            }
            MathRowView(node.exp, parentPath.child(nodeIndex, 1), depth, ctx, scriptLevel = scriptLevel + 1)
        },
        modifier = Modifier
            .padding(horizontal = 2.dp)
            .reportBounds("pow:$nodeTag", ctx.onInspectBounds),
        measurePolicy = PowerMeasurePolicy,
    )
}

@Composable
internal fun FuncCallNodeView(
    node: MathNode.FuncCall,
    parentPath: SlotPath,
    nodeIndex: Int,
    depth: Int,
    scriptLevel: Int,
    fontSize: TextUnit,
    ctx: FormulaRenderContext,
) {
    val nextScript = scriptLevel + 1
    val subSize = ctx.fontSizeFor(depth, nextScript)
    MathAxisRowLayout(modifier = Modifier.padding(horizontal = 2.dp)) {
        val displayName = if (node.name == "log10") "log" else node.name
        Text(
            text = displayName,
            color = ctx.textColor,
            fontSize = fontSize,
            lineHeight = fontSize.mathLineHeight(),
            fontWeight = FontWeight.Medium,
        )
        if (node.name == "log10") {
            Text(
                text = "10",
                color = ctx.textColor,
                fontSize = subSize,
                lineHeight = subSize.mathLineHeight(),
                modifier = Modifier.padding(top = (fontSize.value * 0.35f).dp, end = 1.dp),
            )
        }
        if (node.name == "log" && node.args.size == 2) {
            Box(modifier = Modifier.padding(top = (fontSize.value * 0.32f).dp, end = 2.dp)) {
                MathRowView(node.args[0], parentPath.child(nodeIndex, 0), depth, ctx, scriptLevel = nextScript)
            }
            DelimitedBox(strokeColor = ctx.textColor, isAbs = false) {
                MathRowView(node.args[1], parentPath.child(nodeIndex, 1), depth, ctx, scriptLevel = scriptLevel)
            }
        } else {
            DelimitedBox(strokeColor = ctx.textColor, isAbs = false) {
                MathAxisRowLayout {
                    node.args.forEachIndexed { argIdx, argRow ->
                        if (argIdx > 0) {
                            Text(", ", color = ctx.textColor, fontSize = fontSize, lineHeight = fontSize.mathLineHeight())
                        }
                        MathRowView(argRow, parentPath.child(nodeIndex, argIdx), depth, ctx, scriptLevel = scriptLevel)
                    }
                }
            }
        }
    }
}

@Composable
internal fun SystemNodeView(
    node: MathNode.SystemNode,
    parentPath: SlotPath,
    nodeIndex: Int,
    nextDepth: Int,
    scriptLevel: Int,
    nodeTag: String,
    ctx: FormulaRenderContext,
) {
    Row(
        verticalAlignment = Alignment.CenterVertically,
        modifier = Modifier
            .padding(horizontal = 3.dp)
            .reportBounds("sys:$nodeTag", ctx.onInspectBounds)
            .drawBehind {
                val w = 12.dp.toPx()
                val h = size.height
                val mid = h / 2f
                val path = Path().apply {
                    moveTo(w, 2f)
                    cubicTo(w * 0.3f, 2f, w * 0.55f, mid - 6f, 2f, mid)
                    cubicTo(w * 0.55f, mid + 6f, w * 0.3f, h - 2f, w, h - 2f)
                }
                drawPath(path, ctx.textColor, style = Stroke(1.8.dp.toPx(), cap = StrokeCap.Round, join = StrokeJoin.Round))
            }
            .padding(start = 15.dp, top = 2.dp, bottom = 2.dp),
    ) {
        Column(verticalArrangement = Arrangement.spacedBy(6.dp)) {
            node.rows.forEachIndexed { rIdx, eqRow ->
                MathRowView(eqRow, parentPath.child(nodeIndex, rIdx), nextDepth, ctx, scriptLevel = scriptLevel)
            }
        }
    }
}

@Composable
internal fun DerivNodeView(
    node: MathNode.DerivNode,
    parentPath: SlotPath,
    nodeIndex: Int,
    depth: Int,
    nextDepth: Int,
    scriptLevel: Int,
    fontSize: TextUnit,
    nodeTag: String,
    ctx: FormulaRenderContext,
) {
    val dSize = (fontSize.value * 0.78f).coerceAtLeast(12f).sp
    MathAxisRowLayout(modifier = Modifier.padding(horizontal = 2.dp)) {
        FractionAxisLayout(
            barColor = ctx.textColor,
            vGapDp = 2.dp,
            hPadDp = 3.dp,
            barHeightDp = 1.3.dp,
            nodeTag = "${nodeTag}_d",
            numerator = { Text("d", color = ctx.textColor, fontSize = dSize, lineHeight = dSize.mathLineHeight()) },
            denominator = {
                MathAxisRowLayout {
                    Text("d", color = ctx.textColor, fontSize = dSize, lineHeight = dSize.mathLineHeight())
                    MathRowView(node.variable, parentPath.child(nodeIndex, 0), nextDepth, ctx, scriptLevel = scriptLevel)
                }
            },
        )
        Spacer(Modifier.width(3.dp))
        DelimitedBox(strokeColor = ctx.textColor, isAbs = false) {
            MathRowView(node.body, parentPath.child(nodeIndex, 1), depth, ctx, scriptLevel = scriptLevel)
        }
    }
}

@Composable
internal fun LimitNodeView(
    node: MathNode.LimitNode,
    parentPath: SlotPath,
    nodeIndex: Int,
    depth: Int,
    scriptLevel: Int,
    fontSize: TextUnit,
    ctx: FormulaRenderContext,
) {
    val nextScript = scriptLevel + 1
    val limSize = (fontSize.value * 0.85f).coerceAtLeast(12f).sp
    val subSize = ctx.fontSizeFor(depth, nextScript)
    val dirSize = ctx.fontSizeFor(depth, nextScript + 1)
    MathAxisRowLayout(modifier = Modifier.padding(horizontal = 2.dp)) {
        Column(horizontalAlignment = Alignment.CenterHorizontally, modifier = Modifier.padding(end = 4.dp)) {
            Text("lim", color = ctx.textColor, fontSize = limSize, lineHeight = limSize.mathLineHeight(), fontWeight = FontWeight.Medium)
            MathAxisRowLayout {
                MathRowView(node.variable, parentPath.child(nodeIndex, 0), depth, ctx, scriptLevel = nextScript)
                Text("→", color = ctx.textColor, fontSize = subSize, lineHeight = subSize.mathLineHeight())
                MathRowView(node.target, parentPath.child(nodeIndex, 1), depth, ctx, scriptLevel = nextScript)
                val dirSuffix = when (node.direction) {
                    LimitDirection.LEFT -> "⁻"
                    LimitDirection.RIGHT -> "⁺"
                    LimitDirection.BOTH -> ""
                }
                if (dirSuffix.isNotEmpty()) {
                    Text(dirSuffix, color = ctx.textColor, fontSize = dirSize, lineHeight = dirSize.mathLineHeight())
                }
            }
        }
        MathRowView(node.body, parentPath.child(nodeIndex, 2), depth, ctx, scriptLevel = scriptLevel)
    }
}

@Composable
internal fun IntegralNodeView(
    node: MathNode.IntegralNode,
    parentPath: SlotPath,
    nodeIndex: Int,
    depth: Int,
    scriptLevel: Int,
    fontSize: TextUnit,
    ctx: FormulaRenderContext,
) {
    val nextScript = scriptLevel + 1
    val intSize = (fontSize.value * 1.45f).sp
    MathAxisRowLayout(modifier = Modifier.padding(horizontal = 2.dp)) {
        Text("∫", color = ctx.textColor, fontSize = intSize, lineHeight = intSize.mathLineHeight(), fontFamily = FontFamily.Serif)
        if (node.isDefinite) {
            Column(verticalArrangement = Arrangement.SpaceBetween, modifier = Modifier.padding(end = 3.dp)) {
                MathRowView(node.upper!!, parentPath.child(nodeIndex, 1), depth, ctx, scriptLevel = nextScript)
                Spacer(Modifier.height(4.dp))
                MathRowView(node.lower!!, parentPath.child(nodeIndex, 0), depth, ctx, scriptLevel = nextScript)
            }
        }
        MathRowView(node.body, parentPath.child(nodeIndex, if (node.isDefinite) 2 else 0), depth, ctx, scriptLevel = scriptLevel)
        Spacer(Modifier.width(3.dp))
        Text("d", color = ctx.textColor, fontSize = fontSize, lineHeight = fontSize.mathLineHeight(), fontStyle = FontStyle.Italic)
        MathRowView(node.variable, parentPath.child(nodeIndex, if (node.isDefinite) 3 else 1), depth, ctx, scriptLevel = scriptLevel)
    }
}

@Composable
internal fun DelimitedBox(
    strokeColor: Color,
    isAbs: Boolean,
    content: @Composable () -> Unit,
) {
    val sidePad = if (isAbs) 6.dp else 8.dp
    val policy = remember(sidePad) {
        MeasurePolicy { measurables, constraints ->
            val padX = sidePad.roundToPx()
            val padY = 1.dp.roundToPx()
            val innerP = measurables.first().measure(constraints.copy(minWidth = 0, minHeight = 0))
            layout(
                innerP.width + padX * 2,
                innerP.height + padY * 2,
                alignmentLines = mapOf(MathAxis to padY + innerP.mathAxisOrCenter()),
            ) {
                innerP.placeRelative(padX, padY)
            }
        }
    }
    Layout(
        content = content,
        modifier = Modifier
            .padding(horizontal = 1.dp)
            .drawBehind { drawDelimiterStrokes(strokeColor, isAbs) },
        measurePolicy = policy,
    )
}

private fun DrawScope.drawDelimiterStrokes(
    strokeColor: Color,
    isAbs: Boolean,
) {
    val stroke = 1.6.dp.toPx()
    val h = size.height
    val w = size.width
    if (isAbs) {
        val xInset = 2.5.dp.toPx()
        drawLine(strokeColor, Offset(xInset, 2f), Offset(xInset, h - 2f), stroke, StrokeCap.Round)
        drawLine(strokeColor, Offset(w - xInset, 2f), Offset(w - xInset, h - 2f), stroke, StrokeCap.Round)
    } else {
        val curveW = 6.dp.toPx()
        val leftPath = Path().apply {
            moveTo(curveW, 2f)
            quadraticTo(1f, h / 2f, curveW, h - 2f)
        }
        val rightPath = Path().apply {
            moveTo(w - curveW, 2f)
            quadraticTo(w - 1f, h / 2f, w - curveW, h - 2f)
        }
        drawPath(leftPath, strokeColor, style = Stroke(stroke, cap = StrokeCap.Round))
        drawPath(rightPath, strokeColor, style = Stroke(stroke, cap = StrokeCap.Round))
    }
}
