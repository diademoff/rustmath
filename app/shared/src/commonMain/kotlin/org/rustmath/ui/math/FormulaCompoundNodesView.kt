package org.rustmath.ui.math

import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.Column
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
import org.rustmath.editor.analysis.OdeScopeResolver
import org.rustmath.editor.engine.EditorCommand
import org.rustmath.editor.engine.NodeTarget
import org.rustmath.editor.model.LimitDirection
import org.rustmath.editor.model.MathNode
import org.rustmath.editor.model.SlotPath
import org.rustmath.model.StackDelimDto

private fun TextUnit.mathLineHeight(): TextUnit = (value * 1.2f).sp

@Composable
internal fun FuncHeadView(
    node: MathNode.FuncHead,
    depth: Int,
    scriptLevel: Int,
    fontSize: TextUnit,
    nodeTag: String,
    ctx: FormulaRenderContext,
) {
    val display = MathNotation.displayFuncHead(node.name, ctx.locale)
    val subSize = ctx.fontSizeFor(depth, scriptLevel + 1)
    val fonts = LocalMathFonts.current
    ScriptAttachLayout(
        modifier = Modifier
            .padding(start = 2.dp, end = 1.5.dp)
            .reportBounds("fhead:$nodeTag:${display.base}", ctx.onInspectBounds),
        superscript = display.superscript?.let { sup ->
            {
                Text(
                    text = sup,
                    color = ctx.textColor,
                    fontSize = subSize,
                    lineHeight = subSize.mathLineHeight(),
                    fontFamily = fonts.roman,
                )
            }
        },
        subscript = display.subscript?.let { sub ->
            {
                Text(
                    text = sub,
                    color = ctx.textColor,
                    fontSize = subSize,
                    lineHeight = subSize.mathLineHeight(),
                    fontFamily = fonts.roman,
                )
            }
        },
    ) {
        Text(
            text = display.base,
            color = ctx.textColor,
            fontSize = fontSize,
            lineHeight = fontSize.mathLineHeight(),
            fontFamily = fonts.roman,
            fontWeight = FontWeight.Normal,
        )
    }
}

@Composable
internal fun DerivHeadView(
    node: MathNode.DerivHead,
    parentPath: SlotPath,
    nodeIndex: Int,
    depth: Int,
    nextDepth: Int,
    scriptLevel: Int,
    fontSize: TextUnit,
    nodeTag: String,
    ctx: FormulaRenderContext,
) {
    val dSize = (fontSize.value * 0.80f).coerceAtLeast(12f).sp
    val orderPath = parentPath.child(nodeIndex, 0)
    val varPath = parentPath.child(nodeIndex, 1)
    val showOrder = node.order != null && (!node.order.isEmpty || ctx.isCursorInSlot(orderPath))
    val mirrorCtx = ctx.copy(editable = false, selection = null, caretMap = null, onInspectBounds = null)
    val varCtx = ctx.copy(inBoundVarSlot = true)
    val fonts = LocalMathFonts.current

    FractionAxisLayout(
        barColor = ctx.textColor,
        vGapDp = 1.8.dp,
        hPadDp = 3.dp,
        barHeightDp = 1.15.dp,
        nodeTag = "${nodeTag}_d",
        onInspectBounds = ctx.onInspectBounds,
        numerator = {
            ScriptAttachLayout(
                superscript = if (showOrder) {
                    { MathRowView(node.order!!, orderPath, depth, ctx, scriptLevel = scriptLevel + 1) }
                } else {
                    null
                },
            ) {
                Text("d", color = ctx.textColor, fontSize = dSize, lineHeight = dSize.mathLineHeight(), fontFamily = fonts.roman)
            }
        },
        denominator = {
            MathAxisRowLayout {
                Text("d", color = ctx.textColor, fontSize = dSize, lineHeight = dSize.mathLineHeight(), fontFamily = fonts.roman)
                ScriptAttachLayout(
                    superscript = if (showOrder && !node.order!!.isEmpty) {
                        // Read-only mirrored order in denominator (`d^n / dx^n`) excluded from CaretMap.
                        { MathRowView(node.order, orderPath, depth, mirrorCtx, scriptLevel = scriptLevel + 1) }
                    } else {
                        null
                    },
                ) {
                    MathRowView(node.variable, varPath, nextDepth, varCtx, scriptLevel = scriptLevel)
                }
            }
        },
    )
}

@Composable
internal fun LimitHeadView(
    node: MathNode.LimitHead,
    parentPath: SlotPath,
    nodeIndex: Int,
    depth: Int,
    scriptLevel: Int,
    fontSize: TextUnit,
    nodeTag: String,
    ctx: FormulaRenderContext,
) {
    val nextScript = scriptLevel + 1
    val limSize = (fontSize.value * 0.90f).coerceAtLeast(12f).sp
    val subSize = ctx.fontSizeFor(depth, nextScript)
    val dirSize = ctx.fontSizeFor(depth, nextScript + 1)
    val varCtx = ctx.copy(inBoundVarSlot = true)
    val fonts = LocalMathFonts.current

    OperatorWithLimitsLayout(
        modifier = Modifier
            .padding(start = 2.dp, end = 4.dp)
            .reportBounds("lim:$nodeTag", ctx.onInspectBounds),
        lower = {
            MathAxisRowLayout {
                MathRowView(node.variable, parentPath.child(nodeIndex, 0), depth, varCtx, scriptLevel = nextScript)
                Text("→", color = ctx.textColor, fontSize = subSize, lineHeight = subSize.mathLineHeight(), fontFamily = fonts.roman)
                ScriptAttachLayout(
                    superscript = when (node.direction) {
                        LimitDirection.LEFT -> {
                            { Text("−", color = ctx.textColor, fontSize = dirSize, lineHeight = dirSize.mathLineHeight(), fontFamily = fonts.roman) }
                        }
                        LimitDirection.RIGHT -> {
                            { Text("+", color = ctx.textColor, fontSize = dirSize, lineHeight = dirSize.mathLineHeight(), fontFamily = fonts.roman) }
                        }
                        LimitDirection.BOTH -> null
                    },
                ) {
                    MathRowView(node.target, parentPath.child(nodeIndex, 1), depth, ctx, scriptLevel = nextScript)
                }
            }
        },
    ) {
        Text("lim", color = ctx.textColor, fontSize = limSize, lineHeight = limSize.mathLineHeight(), fontFamily = fonts.roman)
    }
}

@Composable
internal fun SigmaHeadView(
    node: MathNode.SigmaHead,
    parentPath: SlotPath,
    nodeIndex: Int,
    depth: Int,
    scriptLevel: Int,
    fontSize: TextUnit,
    nodeTag: String,
    ctx: FormulaRenderContext,
) {
    val nextScript = scriptLevel + 1
    val sigSize = (fontSize.value * 1.42f).sp
    val subSize = ctx.fontSizeFor(depth, nextScript)
    val varCtx = ctx.copy(inBoundVarSlot = true)
    val fonts = LocalMathFonts.current

    OperatorWithLimitsLayout(
        modifier = Modifier
            .padding(start = 2.dp, end = 4.dp)
            .reportBounds("sigma:$nodeTag", ctx.onInspectBounds),
        upper = { MathRowView(node.upper, parentPath.child(nodeIndex, 2), depth, ctx, scriptLevel = nextScript) },
        lower = {
            MathAxisRowLayout {
                MathRowView(node.variable, parentPath.child(nodeIndex, 0), depth, varCtx, scriptLevel = nextScript)
                Text("=", color = ctx.textColor, fontSize = subSize, lineHeight = subSize.mathLineHeight(), fontFamily = fonts.roman)
                MathRowView(node.lower, parentPath.child(nodeIndex, 1), depth, ctx, scriptLevel = nextScript)
            }
        },
    ) {
        Text("Σ", color = ctx.textColor, fontSize = sigSize, lineHeight = (sigSize.value * 1.02f).sp, fontFamily = fonts.roman)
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
    val showAddPill = ctx.editable && ctx.onStructureAction != null && node.rows.size < 4
    Column(
        horizontalAlignment = Alignment.Start,
        modifier = Modifier
            .padding(horizontal = 3.dp)
            .reportBounds("sys:$nodeTag", ctx.onInspectBounds),
    ) {
        SystemDelimitedStack(delim = StackDelimDto.BRACE, strokeColor = ctx.textColor) {
            Column(verticalArrangement = Arrangement.spacedBy(6.dp)) {
                node.rows.forEachIndexed { rIdx, eqRow ->
                    MathRowView(eqRow, parentPath.child(nodeIndex, rIdx), nextDepth, ctx, scriptLevel = scriptLevel)
                }
            }
        }
        if (showAddPill) {
            Spacer(Modifier.height(4.dp))
            Box(modifier = Modifier.padding(start = 15.dp)) {
                CanvasAddPill(
                    contentDesc = ctx.addRowLabel,
                    tag = "add_sys_row:$nodeTag",
                    onInspectBounds = ctx.onInspectBounds,
                    onClick = { ctx.onStructureAction?.invoke(EditorCommand.AddSystemRow(NodeTarget(parentPath, nodeIndex))) },
                )
            }
        }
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
    val scale = FormulaLayoutMetrics.scaleFor(depth, scriptLevel)
    val intHeightDp = (fontSize.value * 1.75f).coerceAtLeast(32f).dp
    val lowerPath = parentPath.child(nodeIndex, 0)
    val upperPath = parentPath.child(nodeIndex, 1)
    val cursorInBounds = ctx.isCursorInSlot(lowerPath) || ctx.isCursorInSlot(upperPath)
    val showBounds = node.isDefinite && (!node.lower!!.isEmpty || !node.upper!!.isEmpty || cursorInBounds)
    val boundName = OdeScopeResolver.boundVarNameFor(node)
    val bodyCtx = if (boundName != null) ctx.copy(boundVars = ctx.boundVars + boundName) else ctx
    val varCtx = ctx.copy(inBoundVarSlot = true)
    val fonts = LocalMathFonts.current

    MathAxisRowLayout(modifier = Modifier.padding(horizontal = 2.dp)) {
        TexIntegralGlyph(color = ctx.textColor, heightDp = intHeightDp, scale = scale)
        if (showBounds) {
            Column(verticalArrangement = Arrangement.SpaceBetween, modifier = Modifier.padding(end = 3.dp)) {
                MathRowView(node.upper!!, upperPath, depth, ctx, scriptLevel = nextScript)
                Spacer(Modifier.height(4.dp))
                MathRowView(node.lower!!, lowerPath, depth, ctx, scriptLevel = nextScript)
            }
        }
        MathRowView(node.body, parentPath.child(nodeIndex, 2), depth, bodyCtx, scriptLevel = scriptLevel)
        Spacer(Modifier.width(4.dp))
        Text("d", color = ctx.textColor, fontSize = fontSize, lineHeight = fontSize.mathLineHeight(), fontFamily = fonts.roman)
        MathRowView(node.variable, parentPath.child(nodeIndex, 3), depth, varCtx, scriptLevel = scriptLevel)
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

private fun DrawScope.drawDelimiterStrokes(strokeColor: Color, isAbs: Boolean) {
    val stroke = 1.4.dp.toPx()
    val h = size.height
    val w = size.width
    if (isAbs) {
        val xInset = 2.5.dp.toPx()
        drawLine(strokeColor, Offset(xInset, 2f), Offset(xInset, h - 2f), stroke, StrokeCap.Butt)
        drawLine(strokeColor, Offset(w - xInset, 2f), Offset(w - xInset, h - 2f), stroke, StrokeCap.Butt)
    } else {
        val curveW = 7.dp.toPx().coerceAtMost(w * 0.45f)
        drawTexParen(isOpen = true, color = strokeColor, leftX = 0f, widthPx = curveW, heightPx = h)
        drawTexParen(isOpen = false, color = strokeColor, leftX = w - curveW, widthPx = curveW, heightPx = h)
    }
}
