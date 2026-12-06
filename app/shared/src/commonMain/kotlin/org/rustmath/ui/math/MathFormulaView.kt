package org.rustmath.ui.math

import androidx.compose.animation.core.RepeatMode
import androidx.compose.animation.core.animateFloat
import androidx.compose.animation.core.infiniteRepeatable
import androidx.compose.animation.core.rememberInfiniteTransition
import androidx.compose.animation.core.tween
import androidx.compose.foundation.Canvas
import androidx.compose.foundation.ExperimentalFoundationApi
import androidx.compose.foundation.background
import androidx.compose.foundation.border
import androidx.compose.foundation.combinedClickable
import androidx.compose.foundation.interaction.MutableInteractionSource
import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.Row
import androidx.compose.foundation.layout.Spacer
import androidx.compose.foundation.layout.defaultMinSize
import androidx.compose.foundation.layout.height
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.width
import androidx.compose.foundation.shape.RoundedCornerShape
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.runtime.getValue
import androidx.compose.runtime.remember
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.draw.alpha
import androidx.compose.ui.draw.clip
import androidx.compose.ui.draw.drawBehind
import androidx.compose.ui.geometry.Offset
import androidx.compose.ui.geometry.Rect
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.graphics.Path
import androidx.compose.ui.graphics.PathEffect
import androidx.compose.ui.graphics.StrokeCap
import androidx.compose.ui.graphics.StrokeJoin
import androidx.compose.ui.graphics.drawscope.Stroke
import androidx.compose.ui.layout.AlignmentLine
import androidx.compose.ui.layout.HorizontalAlignmentLine
import androidx.compose.ui.layout.Layout
import androidx.compose.ui.layout.Placeable
import androidx.compose.ui.layout.boundsInRoot
import androidx.compose.ui.layout.onGloballyPositioned
import androidx.compose.ui.text.font.FontFamily
import androidx.compose.ui.text.font.FontStyle
import androidx.compose.ui.text.font.FontWeight
import androidx.compose.ui.unit.Constraints
import androidx.compose.ui.unit.Dp
import androidx.compose.ui.unit.TextUnit
import androidx.compose.ui.unit.dp
import androidx.compose.ui.unit.sp
import org.rustmath.editor.model.LimitDirection
import org.rustmath.editor.model.MathNode
import org.rustmath.editor.model.NormalizedRange
import org.rustmath.editor.model.RowNode
import org.rustmath.editor.model.Selection
import org.rustmath.editor.model.SlotPath
import org.rustmath.editor.model.TokenKind
import org.rustmath.editor.model.TreeOps
import kotlin.math.roundToInt

/**
 * TeX-style mathematical axis alignment line (`HorizontalAlignmentLine`).
 *
 * Every math construct exports its exact mathematical axis:
 * - Fraction -> vertical center of the vinculum bar
 * - Power -> mathematical axis of its base
 * - Sqrt / NthRoot -> mathematical axis of its radicand
 * - Token / Parens / Abs / System -> vertical center of its content
 *
 * Aligning siblings on [MathAxis] guarantees that `=`, `+`, `x`, and the main bar of
 * asymmetric 3-story fractions sit on the exact same horizontal line.
 */
val MathAxis = HorizontalAlignmentLine(::minOf)

private fun Placeable.mathAxisOrCenter(): Int {
    val line = this[MathAxis]
    return if (line == AlignmentLine.Unspecified) height / 2 else line
}

/**
 * Recursive 2D mathematical formula renderer built on Compose `Layout` + `Canvas` with
 * TeX-style [MathAxis] alignment.
 */
@Composable
fun MathFormulaView(
    root: RowNode,
    modifier: Modifier = Modifier,
    baseFontSize: TextUnit = 28.sp,
    textColor: Color = MaterialTheme.colorScheme.onSurface,
    editable: Boolean = false,
    selection: Selection = Selection(),
    highlightEmptySlots: Boolean = false,
    onTapSlot: ((SlotPath, Int) -> Unit)? = null,
    onLongPressNode: ((SlotPath, Int) -> Unit)? = null,
    onInspectBounds: ((tag: String, bounds: Rect) -> Unit)? = null,
) {
    val normalized = remember(root, selection, editable) {
        if (editable) TreeOps.normalizeSelection(root, selection) else null
    }

    val cursorAlpha = if (editable && normalized != null && normalized.isEmpty) {
        val transition = rememberInfiniteTransition(label = "cursorBlink")
        val a by transition.animateFloat(
            initialValue = 1f,
            targetValue = 0.15f,
            animationSpec = infiniteRepeatable(
                animation = tween(durationMillis = 520),
                repeatMode = RepeatMode.Reverse,
            ),
            label = "cursorAlpha",
        )
        a
    } else {
        0f
    }

    MathRowView(
        row = root,
        path = SlotPath(),
        baseFontSize = baseFontSize,
        depth = 0,
        textColor = textColor,
        editable = editable,
        selection = normalized,
        cursorAlpha = cursorAlpha,
        highlightEmptySlots = highlightEmptySlots,
        onTapSlot = onTapSlot,
        onLongPressNode = onLongPressNode,
        onInspectBounds = onInspectBounds,
        modifier = modifier,
    )
}

private fun Modifier.reportBounds(
    tag: String,
    inspector: ((String, Rect) -> Unit)?,
): Modifier = if (inspector != null) {
    this.onGloballyPositioned { coords -> inspector(tag, coords.boundsInRoot()) }
} else {
    this
}

private fun pathTag(path: SlotPath): String =
    if (path.isRoot) "root" else path.steps.joinToString(".") { "${it.nodeIndex}_${it.slotIndex}" }

@OptIn(ExperimentalFoundationApi::class)
@Composable
private fun MathRowView(
    row: RowNode,
    path: SlotPath,
    baseFontSize: TextUnit,
    depth: Int,
    textColor: Color,
    editable: Boolean,
    selection: NormalizedRange?,
    cursorAlpha: Float,
    highlightEmptySlots: Boolean,
    onTapSlot: ((SlotPath, Int) -> Unit)?,
    onLongPressNode: ((SlotPath, Int) -> Unit)?,
    onInspectBounds: ((String, Rect) -> Unit)?,
    modifier: Modifier = Modifier,
) {
    val scale = FormulaLayoutMetrics.scaleForDepth(depth)
    val fontSize = (baseFontSize.value * scale).coerceAtLeast(12f).sp
    val isActiveSlot = editable && selection != null && selection.path == path
    val primaryColor = MaterialTheme.colorScheme.primary
    val primaryContainer = MaterialTheme.colorScheme.primaryContainer
    val outlineVariant = MaterialTheme.colorScheme.outlineVariant

    val slotModifier = if (isActiveSlot && !path.isRoot) {
        modifier
            .clip(RoundedCornerShape(6.dp))
            .background(primaryContainer.copy(alpha = 0.22f))
            .border(1.dp, primaryColor.copy(alpha = 0.45f), RoundedCornerShape(6.dp))
            .padding(horizontal = 3.dp, vertical = 1.dp)
    } else {
        modifier
    }.reportBounds("slot:${pathTag(path)}", onInspectBounds)

    if (row.isEmpty) {
        val emptyTint = if (highlightEmptySlots) primaryColor else outlineVariant
        val minW = (fontSize.value * 0.9f).coerceAtLeast(18f).dp
        val minH = (fontSize.value * 1.15f).coerceAtLeast(24f).dp
        Box(
            contentAlignment = Alignment.Center,
            modifier = slotModifier
                .defaultMinSize(minWidth = minW, minHeight = minH)
                .clip(RoundedCornerShape(5.dp))
                .drawBehind {
                    drawRoundRect(
                        color = if (isActiveSlot) primaryColor else emptyTint,
                        style = Stroke(
                            width = if (isActiveSlot) 1.5.dp.toPx() else 1.2.dp.toPx(),
                            pathEffect = PathEffect.dashPathEffect(floatArrayOf(6f, 4f)),
                        ),
                    )
                }
                .then(
                    if (editable && onTapSlot != null) {
                        Modifier.combinedClickable(
                            interactionSource = remember { MutableInteractionSource() },
                            indication = null,
                            onClick = { onTapSlot(path, 0) },
                            onLongClick = { onLongPressNode?.invoke(path, 0) },
                        )
                    } else {
                        Modifier
                    },
                )
                .padding(horizontal = 4.dp, vertical = 2.dp),
        ) {
            if (isActiveSlot && selection != null && selection.isEmpty) {
                CursorCaret(heightDp = (fontSize.value * 1.05f).dp, color = primaryColor, alpha = cursorAlpha)
            }
        }
        return
    }

    MathAxisRowLayout(
        modifier = slotModifier.then(
            if (editable && onTapSlot != null) {
                Modifier.combinedClickable(
                    interactionSource = remember { MutableInteractionSource() },
                    indication = null,
                    onClick = { onTapSlot(path, row.size) },
                    onLongClick = { onLongPressNode?.invoke(path, row.size) },
                )
            } else {
                Modifier
            },
        ),
    ) {
        if (isActiveSlot && selection != null && selection.isEmpty && selection.start == 0) {
            CursorCaret(heightDp = (fontSize.value * 1.1f).dp, color = primaryColor, alpha = cursorAlpha)
        }

        row.children.forEachIndexed { idx, child ->
            val isSelected = isActiveSlot && selection != null && !selection.isEmpty && idx in selection.start until selection.end
            val isSelStart = isSelected && idx == selection!!.start
            val isSelEnd = isSelected && idx == selection!!.end - 1

            val itemMod = Modifier
                .then(
                    if (isSelected) {
                        Modifier
                            .background(
                                color = primaryContainer.copy(alpha = 0.72f),
                                shape = RoundedCornerShape(
                                    topStart = if (isSelStart) 6.dp else 0.dp,
                                    bottomStart = if (isSelStart) 6.dp else 0.dp,
                                    topEnd = if (isSelEnd) 6.dp else 0.dp,
                                    bottomEnd = if (isSelEnd) 6.dp else 0.dp,
                                ),
                            )
                            .padding(horizontal = 1.dp, vertical = 1.dp)
                    } else {
                        Modifier
                    },
                )
                .then(
                    if (editable && onTapSlot != null) {
                        Modifier.combinedClickable(
                            interactionSource = remember { MutableInteractionSource() },
                            indication = null,
                            onClick = { onTapSlot(path, idx + 1) },
                            onLongClick = {
                                onTapSlot(path, idx + 1)
                                onLongPressNode?.invoke(path, idx)
                            },
                        )
                    } else {
                        Modifier
                    },
                )

            AxisPreservingWrapper(modifier = itemMod) {
                MathNodeView(
                    node = child,
                    parentPath = path,
                    nodeIndex = idx,
                    baseFontSize = baseFontSize,
                    depth = depth,
                    textColor = textColor,
                    editable = editable,
                    selection = selection,
                    cursorAlpha = cursorAlpha,
                    highlightEmptySlots = highlightEmptySlots,
                    onTapSlot = onTapSlot,
                    onLongPressNode = onLongPressNode,
                    onInspectBounds = onInspectBounds,
                )
            }

            if (isActiveSlot && selection != null && selection.isEmpty && selection.start == idx + 1) {
                CursorCaret(heightDp = (fontSize.value * 1.1f).dp, color = primaryColor, alpha = cursorAlpha)
            }
        }
    }
}

/**
 * Places children horizontally so every child's [MathAxis] sits on the exact same vertical coordinate,
 * and exports that shared axis upward to enclosing constructs.
 */
@Composable
private fun MathAxisRowLayout(
    modifier: Modifier = Modifier,
    content: @Composable () -> Unit,
) {
    Layout(content = content, modifier = modifier) { measurables, constraints ->
        val loose = constraints.copy(minWidth = 0, minHeight = 0)
        val placeables = measurables.map { it.measure(loose) }
        if (placeables.isEmpty()) {
            return@Layout layout(0, 0, alignmentLines = mapOf(MathAxis to 0)) {}
        }

        val axes = placeables.map { it.mathAxisOrCenter() }
        val maxAbove = axes.maxOrNull() ?: 0
        val maxBelow = placeables.indices.maxOf { i -> placeables[i].height - axes[i] }
        val totalWidth = placeables.sumOf { it.width }
        val totalHeight = maxAbove + maxBelow

        layout(totalWidth, totalHeight, alignmentLines = mapOf(MathAxis to maxAbove)) {
            var x = 0
            for (i in placeables.indices) {
                val p = placeables[i]
                val y = maxAbove - axes[i]
                p.placeRelative(x, y)
                x += p.width
            }
        }
    }
}

/**
 * Single-child wrapper that preserves the inner child's [MathAxis] alignment line even when
 * selection background/clickable modifiers wrap it.
 */
@Composable
private fun AxisPreservingWrapper(
    modifier: Modifier = Modifier,
    content: @Composable () -> Unit,
) {
    Layout(content = content, modifier = modifier) { measurables, constraints ->
        val p = measurables.first().measure(constraints.copy(minWidth = 0, minHeight = 0))
        val axis = p.mathAxisOrCenter()
        layout(p.width, p.height, alignmentLines = mapOf(MathAxis to axis)) {
            p.placeRelative(0, 0)
        }
    }
}

@Composable
private fun CursorCaret(
    heightDp: Dp,
    color: Color,
    alpha: Float,
) {
    Box(
        modifier = Modifier
            .width(2.2.dp)
            .height(heightDp.coerceIn(16.dp, 38.dp))
            .alpha(alpha)
            .clip(RoundedCornerShape(1.dp))
            .background(color),
    )
}

@Composable
private fun MathNodeView(
    node: MathNode,
    parentPath: SlotPath,
    nodeIndex: Int,
    baseFontSize: TextUnit,
    depth: Int,
    textColor: Color,
    editable: Boolean,
    selection: NormalizedRange?,
    cursorAlpha: Float,
    highlightEmptySlots: Boolean,
    onTapSlot: ((SlotPath, Int) -> Unit)?,
    onLongPressNode: ((SlotPath, Int) -> Unit)?,
    onInspectBounds: ((String, Rect) -> Unit)?,
) {
    val scale = FormulaLayoutMetrics.scaleForDepth(depth)
    val fontSize = (baseFontSize.value * scale).coerceAtLeast(12f).sp
    val nextDepth = depth + 1
    val nodeTag = "${pathTag(parentPath)}#$nodeIndex"

    when (node) {
        is MathNode.Token -> {
            val isItalicVar = node.kind == TokenKind.VARIABLE && node.text.length <= 2
            val isOpOrRel = node.kind == TokenKind.OPERATOR || node.kind == TokenKind.RELATION
            val hPad = when (node.kind) {
                TokenKind.RELATION -> 5.dp
                TokenKind.OPERATOR -> 2.5.dp
                TokenKind.COMMA -> 2.dp
                else -> 0.5.dp
            }
            Text(
                text = node.text,
                color = textColor,
                fontSize = fontSize,
                fontFamily = if (isItalicVar) FontFamily.Serif else FontFamily.SansSerif,
                fontStyle = if (isItalicVar) FontStyle.Italic else FontStyle.Normal,
                fontWeight = if (isOpOrRel) FontWeight.Normal else FontWeight.Medium,
                modifier = Modifier
                    .padding(horizontal = hPad)
                    .reportBounds("tok:$nodeTag:${node.text}", onInspectBounds),
            )
        }

        is MathNode.Fraction -> {
            val vGapDp = (3.5f * scale).coerceAtLeast(2f).dp
            val hPadDp = (6f * scale).coerceAtLeast(4f).dp
            val barHeightDp = (1.6f * scale).coerceAtLeast(1.2f).dp

            FractionAxisLayout(
                barColor = textColor,
                vGapDp = vGapDp,
                hPadDp = hPadDp,
                barHeightDp = barHeightDp,
                nodeTag = nodeTag,
                onInspectBounds = onInspectBounds,
                numerator = {
                    MathRowView(
                        row = node.num,
                        path = parentPath.child(nodeIndex, 0),
                        baseFontSize = baseFontSize,
                        depth = nextDepth,
                        textColor = textColor,
                        editable = editable,
                        selection = selection,
                        cursorAlpha = cursorAlpha,
                        highlightEmptySlots = highlightEmptySlots,
                        onTapSlot = onTapSlot,
                        onLongPressNode = onLongPressNode,
                        onInspectBounds = onInspectBounds,
                    )
                },
                denominator = {
                    MathRowView(
                        row = node.den,
                        path = parentPath.child(nodeIndex, 1),
                        baseFontSize = baseFontSize,
                        depth = nextDepth,
                        textColor = textColor,
                        editable = editable,
                        selection = selection,
                        cursorAlpha = cursorAlpha,
                        highlightEmptySlots = highlightEmptySlots,
                        onTapSlot = onTapSlot,
                        onLongPressNode = onLongPressNode,
                        onInspectBounds = onInspectBounds,
                    )
                },
            )
        }

        is MathNode.Power -> {
            val needsBaseParens = node.base.size == 1 && (
                node.base.children[0] is MathNode.Fraction ||
                    node.base.children[0] is MathNode.Sqrt ||
                    node.base.children[0] is MathNode.NthRoot
                )
            Layout(
                content = {
                    if (needsBaseParens) {
                        DelimitedBox(strokeColor = textColor, isAbs = false) {
                            MathRowView(
                                row = node.base,
                                path = parentPath.child(nodeIndex, 0),
                                baseFontSize = baseFontSize,
                                depth = depth,
                                textColor = textColor,
                                editable = editable,
                                selection = selection,
                                cursorAlpha = cursorAlpha,
                                highlightEmptySlots = highlightEmptySlots,
                                onTapSlot = onTapSlot,
                                onLongPressNode = onLongPressNode,
                                onInspectBounds = onInspectBounds,
                            )
                        }
                    } else {
                        MathRowView(
                            row = node.base,
                            path = parentPath.child(nodeIndex, 0),
                            baseFontSize = baseFontSize,
                            depth = depth,
                            textColor = textColor,
                            editable = editable,
                            selection = selection,
                            cursorAlpha = cursorAlpha,
                            highlightEmptySlots = highlightEmptySlots,
                            onTapSlot = onTapSlot,
                            onLongPressNode = onLongPressNode,
                            onInspectBounds = onInspectBounds,
                        )
                    }
                    MathRowView(
                        row = node.exp,
                        path = parentPath.child(nodeIndex, 1),
                        baseFontSize = baseFontSize,
                        depth = nextDepth,
                        textColor = textColor,
                        editable = editable,
                        selection = selection,
                        cursorAlpha = cursorAlpha,
                        highlightEmptySlots = highlightEmptySlots,
                        onTapSlot = onTapSlot,
                        onLongPressNode = onLongPressNode,
                        onInspectBounds = onInspectBounds,
                    )
                },
                modifier = Modifier
                    .padding(horizontal = 1.dp)
                    .reportBounds("pow:$nodeTag", onInspectBounds),
            ) { measurables, constraints ->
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
        }

        is MathNode.Sqrt -> {
            RadicalAxisLayout(
                strokeColor = textColor,
                scale = scale,
                nodeTag = nodeTag,
                onInspectBounds = onInspectBounds,
                degree = null,
                radicand = {
                    MathRowView(
                        row = node.radicand,
                        path = parentPath.child(nodeIndex, 0),
                        baseFontSize = baseFontSize,
                        depth = depth,
                        textColor = textColor,
                        editable = editable,
                        selection = selection,
                        cursorAlpha = cursorAlpha,
                        highlightEmptySlots = highlightEmptySlots,
                        onTapSlot = onTapSlot,
                        onLongPressNode = onLongPressNode,
                        onInspectBounds = onInspectBounds,
                    )
                },
            )
        }

        is MathNode.NthRoot -> {
            RadicalAxisLayout(
                strokeColor = textColor,
                scale = scale,
                nodeTag = nodeTag,
                onInspectBounds = onInspectBounds,
                degree = {
                    MathRowView(
                        row = node.degree,
                        path = parentPath.child(nodeIndex, 0),
                        baseFontSize = baseFontSize,
                        depth = nextDepth,
                        textColor = textColor,
                        editable = editable,
                        selection = selection,
                        cursorAlpha = cursorAlpha,
                        highlightEmptySlots = highlightEmptySlots,
                        onTapSlot = onTapSlot,
                        onLongPressNode = onLongPressNode,
                        onInspectBounds = onInspectBounds,
                    )
                },
                radicand = {
                    MathRowView(
                        row = node.radicand,
                        path = parentPath.child(nodeIndex, 1),
                        baseFontSize = baseFontSize,
                        depth = depth,
                        textColor = textColor,
                        editable = editable,
                        selection = selection,
                        cursorAlpha = cursorAlpha,
                        highlightEmptySlots = highlightEmptySlots,
                        onTapSlot = onTapSlot,
                        onLongPressNode = onLongPressNode,
                        onInspectBounds = onInspectBounds,
                    )
                },
            )
        }

        is MathNode.Abs -> {
            DelimitedBox(strokeColor = textColor, isAbs = true) {
                MathRowView(
                    row = node.inner,
                    path = parentPath.child(nodeIndex, 0),
                    baseFontSize = baseFontSize,
                    depth = depth,
                    textColor = textColor,
                    editable = editable,
                    selection = selection,
                    cursorAlpha = cursorAlpha,
                    highlightEmptySlots = highlightEmptySlots,
                    onTapSlot = onTapSlot,
                    onLongPressNode = onLongPressNode,
                    onInspectBounds = onInspectBounds,
                )
            }
        }

        is MathNode.Parens -> {
            DelimitedBox(strokeColor = textColor, isAbs = false) {
                MathRowView(
                    row = node.inner,
                    path = parentPath.child(nodeIndex, 0),
                    baseFontSize = baseFontSize,
                    depth = depth,
                    textColor = textColor,
                    editable = editable,
                    selection = selection,
                    cursorAlpha = cursorAlpha,
                    highlightEmptySlots = highlightEmptySlots,
                    onTapSlot = onTapSlot,
                    onLongPressNode = onLongPressNode,
                    onInspectBounds = onInspectBounds,
                )
            }
        }

        is MathNode.FuncCall -> {
            MathAxisRowLayout(modifier = Modifier.padding(horizontal = 1.dp)) {
                val displayName = if (node.name == "log10") "log" else node.name
                Text(
                    text = displayName,
                    color = textColor,
                    fontSize = fontSize,
                    fontWeight = FontWeight.Medium,
                )
                if (node.name == "log10") {
                    Text(
                        text = "10",
                        color = textColor,
                        fontSize = (fontSize.value * 0.6f).sp,
                        modifier = Modifier.padding(top = (fontSize.value * 0.35f).dp, end = 1.dp),
                    )
                }
                if (node.name == "log" && node.args.size == 2) {
                    // Slot 0 is subscript base (left), slot 1 is argument (right) matching reading order.
                    Box(modifier = Modifier.padding(top = (fontSize.value * 0.32f).dp, end = 2.dp)) {
                        MathRowView(
                            row = node.args[0],
                            path = parentPath.child(nodeIndex, 0),
                            baseFontSize = baseFontSize,
                            depth = nextDepth,
                            textColor = textColor,
                            editable = editable,
                            selection = selection,
                            cursorAlpha = cursorAlpha,
                            highlightEmptySlots = highlightEmptySlots,
                            onTapSlot = onTapSlot,
                            onLongPressNode = onLongPressNode,
                            onInspectBounds = onInspectBounds,
                        )
                    }
                    DelimitedBox(strokeColor = textColor, isAbs = false) {
                        MathRowView(
                            row = node.args[1],
                            path = parentPath.child(nodeIndex, 1),
                            baseFontSize = baseFontSize,
                            depth = depth,
                            textColor = textColor,
                            editable = editable,
                            selection = selection,
                            cursorAlpha = cursorAlpha,
                            highlightEmptySlots = highlightEmptySlots,
                            onTapSlot = onTapSlot,
                            onLongPressNode = onLongPressNode,
                            onInspectBounds = onInspectBounds,
                        )
                    }
                } else {
                    DelimitedBox(strokeColor = textColor, isAbs = false) {
                        MathAxisRowLayout {
                            node.args.forEachIndexed { argIdx, argRow ->
                                if (argIdx > 0) {
                                    Text(", ", color = textColor, fontSize = fontSize)
                                }
                                MathRowView(
                                    row = argRow,
                                    path = parentPath.child(nodeIndex, argIdx),
                                    baseFontSize = baseFontSize,
                                    depth = depth,
                                    textColor = textColor,
                                    editable = editable,
                                    selection = selection,
                                    cursorAlpha = cursorAlpha,
                                    highlightEmptySlots = highlightEmptySlots,
                                    onTapSlot = onTapSlot,
                                    onLongPressNode = onLongPressNode,
                                    onInspectBounds = onInspectBounds,
                                )
                            }
                        }
                    }
                }
            }
        }

        is MathNode.SystemNode -> {
            Row(
                verticalAlignment = Alignment.CenterVertically,
                modifier = Modifier
                    .padding(horizontal = 3.dp)
                    .reportBounds("sys:$nodeTag", onInspectBounds)
                    .drawBehind {
                        val w = 12.dp.toPx()
                        val h = size.height
                        val mid = h / 2f
                        val path = Path().apply {
                            moveTo(w, 2f)
                            cubicTo(w * 0.3f, 2f, w * 0.55f, mid - 6f, 2f, mid)
                            cubicTo(w * 0.55f, mid + 6f, w * 0.3f, h - 2f, w, h - 2f)
                        }
                        drawPath(
                            path = path,
                            color = textColor,
                            style = Stroke(width = 1.8.dp.toPx(), cap = StrokeCap.Round, join = StrokeJoin.Round),
                        )
                    }
                    .padding(start = 15.dp, top = 2.dp, bottom = 2.dp),
            ) {
                Column(verticalArrangement = Arrangement.spacedBy(6.dp)) {
                    node.rows.forEachIndexed { rIdx, eqRow ->
                        MathRowView(
                            row = eqRow,
                            path = parentPath.child(nodeIndex, rIdx),
                            baseFontSize = baseFontSize,
                            depth = nextDepth,
                            textColor = textColor,
                            editable = editable,
                            selection = selection,
                            cursorAlpha = cursorAlpha,
                            highlightEmptySlots = highlightEmptySlots,
                            onTapSlot = onTapSlot,
                            onLongPressNode = onLongPressNode,
                            onInspectBounds = onInspectBounds,
                        )
                    }
                }
            }
        }

        is MathNode.DerivNode -> {
            MathAxisRowLayout {
                FractionAxisLayout(
                    barColor = textColor,
                    vGapDp = 2.dp,
                    hPadDp = 3.dp,
                    barHeightDp = 1.3.dp,
                    nodeTag = "${nodeTag}_d",
                    onInspectBounds = null,
                    numerator = { Text("d", color = textColor, fontSize = (fontSize.value * 0.78f).coerceAtLeast(12f).sp) },
                    denominator = {
                        MathAxisRowLayout {
                            Text("d", color = textColor, fontSize = (fontSize.value * 0.78f).coerceAtLeast(12f).sp)
                            MathRowView(
                                row = node.variable,
                                path = parentPath.child(nodeIndex, 0),
                                baseFontSize = baseFontSize,
                                depth = nextDepth,
                                textColor = textColor,
                                editable = editable,
                                selection = selection,
                                cursorAlpha = cursorAlpha,
                                highlightEmptySlots = highlightEmptySlots,
                                onTapSlot = onTapSlot,
                                onLongPressNode = onLongPressNode,
                                onInspectBounds = onInspectBounds,
                            )
                        }
                    },
                )
                Spacer(Modifier.width(3.dp))
                DelimitedBox(strokeColor = textColor, isAbs = false) {
                    MathRowView(
                        row = node.body,
                        path = parentPath.child(nodeIndex, 1),
                        baseFontSize = baseFontSize,
                        depth = depth,
                        textColor = textColor,
                        editable = editable,
                        selection = selection,
                        cursorAlpha = cursorAlpha,
                        highlightEmptySlots = highlightEmptySlots,
                        onTapSlot = onTapSlot,
                        onLongPressNode = onLongPressNode,
                        onInspectBounds = onInspectBounds,
                    )
                }
            }
        }

        is MathNode.LimitNode -> {
            MathAxisRowLayout {
                Column(
                    horizontalAlignment = Alignment.CenterHorizontally,
                    modifier = Modifier.padding(end = 4.dp),
                ) {
                    Text("lim", color = textColor, fontSize = (fontSize.value * 0.85f).sp, fontWeight = FontWeight.Medium)
                    MathAxisRowLayout {
                        MathRowView(
                            row = node.variable,
                            path = parentPath.child(nodeIndex, 0),
                            baseFontSize = baseFontSize,
                            depth = nextDepth,
                            textColor = textColor,
                            editable = editable,
                            selection = selection,
                            cursorAlpha = cursorAlpha,
                            highlightEmptySlots = highlightEmptySlots,
                            onTapSlot = onTapSlot,
                            onLongPressNode = onLongPressNode,
                            onInspectBounds = onInspectBounds,
                        )
                        Text("→", color = textColor, fontSize = (fontSize.value * 0.62f).coerceAtLeast(12f).sp)
                        MathRowView(
                            row = node.target,
                            path = parentPath.child(nodeIndex, 1),
                            baseFontSize = baseFontSize,
                            depth = nextDepth,
                            textColor = textColor,
                            editable = editable,
                            selection = selection,
                            cursorAlpha = cursorAlpha,
                            highlightEmptySlots = highlightEmptySlots,
                            onTapSlot = onTapSlot,
                            onLongPressNode = onLongPressNode,
                            onInspectBounds = onInspectBounds,
                        )
                        val dirSuffix = when (node.direction) {
                            LimitDirection.LEFT -> "⁻"
                            LimitDirection.RIGHT -> "⁺"
                            LimitDirection.BOTH -> ""
                        }
                        if (dirSuffix.isNotEmpty()) {
                            Text(dirSuffix, color = textColor, fontSize = (fontSize.value * 0.55f).sp)
                        }
                    }
                }
                MathRowView(
                    row = node.body,
                    path = parentPath.child(nodeIndex, 2),
                    baseFontSize = baseFontSize,
                    depth = depth,
                    textColor = textColor,
                    editable = editable,
                    selection = selection,
                    cursorAlpha = cursorAlpha,
                    highlightEmptySlots = highlightEmptySlots,
                    onTapSlot = onTapSlot,
                    onLongPressNode = onLongPressNode,
                    onInspectBounds = onInspectBounds,
                )
            }
        }

        is MathNode.IntegralNode -> {
            MathAxisRowLayout {
                Text("∫", color = textColor, fontSize = (fontSize.value * 1.45f).sp, fontFamily = FontFamily.Serif)
                if (node.isDefinite) {
                    Column(
                        verticalArrangement = Arrangement.SpaceBetween,
                        modifier = Modifier.padding(end = 3.dp),
                    ) {
                        MathRowView(
                            row = node.upper!!,
                            path = parentPath.child(nodeIndex, 1),
                            baseFontSize = baseFontSize,
                            depth = nextDepth,
                            textColor = textColor,
                            editable = editable,
                            selection = selection,
                            cursorAlpha = cursorAlpha,
                            highlightEmptySlots = highlightEmptySlots,
                            onTapSlot = onTapSlot,
                            onLongPressNode = onLongPressNode,
                            onInspectBounds = onInspectBounds,
                        )
                        Spacer(Modifier.height(4.dp))
                        MathRowView(
                            row = node.lower!!,
                            path = parentPath.child(nodeIndex, 0),
                            baseFontSize = baseFontSize,
                            depth = nextDepth,
                            textColor = textColor,
                            editable = editable,
                            selection = selection,
                            cursorAlpha = cursorAlpha,
                            highlightEmptySlots = highlightEmptySlots,
                            onTapSlot = onTapSlot,
                            onLongPressNode = onLongPressNode,
                            onInspectBounds = onInspectBounds,
                        )
                    }
                }
                MathRowView(
                    row = node.body,
                    path = parentPath.child(nodeIndex, if (node.isDefinite) 2 else 0),
                    baseFontSize = baseFontSize,
                    depth = depth,
                    textColor = textColor,
                    editable = editable,
                    selection = selection,
                    cursorAlpha = cursorAlpha,
                    highlightEmptySlots = highlightEmptySlots,
                    onTapSlot = onTapSlot,
                    onLongPressNode = onLongPressNode,
                    onInspectBounds = onInspectBounds,
                )
                Spacer(Modifier.width(3.dp))
                Text("d", color = textColor, fontSize = fontSize, fontStyle = FontStyle.Italic)
                MathRowView(
                    row = node.variable,
                    path = parentPath.child(nodeIndex, if (node.isDefinite) 3 else 1),
                    baseFontSize = baseFontSize,
                    depth = depth,
                    textColor = textColor,
                    editable = editable,
                    selection = selection,
                    cursorAlpha = cursorAlpha,
                    highlightEmptySlots = highlightEmptySlots,
                    onTapSlot = onTapSlot,
                    onLongPressNode = onLongPressNode,
                    onInspectBounds = onInspectBounds,
                )
            }
        }
    }
}

@Composable
private fun FractionAxisLayout(
    barColor: Color,
    vGapDp: Dp,
    hPadDp: Dp,
    barHeightDp: Dp,
    nodeTag: String,
    onInspectBounds: ((String, Rect) -> Unit)?,
    numerator: @Composable () -> Unit,
    denominator: @Composable () -> Unit,
) {
    Layout(
        content = {
            Box(Modifier.reportBounds("frac_num:$nodeTag", onInspectBounds)) { numerator() }
            Box(
                Modifier
                    .background(barColor, RoundedCornerShape(1.dp))
                    .reportBounds("frac_bar:$nodeTag", onInspectBounds),
            )
            Box(Modifier.reportBounds("frac_den:$nodeTag", onInspectBounds)) { denominator() }
        },
        modifier = Modifier
            .padding(horizontal = 3.dp)
            .reportBounds("frac:$nodeTag", onInspectBounds),
    ) { measurables, constraints ->
        val loose = constraints.copy(minWidth = 0, minHeight = 0)
        val numP = measurables[0].measure(loose)
        val denP = measurables[2].measure(loose)
        val vGap = vGapDp.roundToPx()
        val hPad = hPadDp.roundToPx()
        val barH = barHeightDp.roundToPx().coerceAtLeast(2)
        val width = maxOf(numP.width, denP.width) + hPad * 2
        val barP = measurables[1].measure(Constraints.fixed(width = width, height = barH))
        val barY = numP.height + vGap
        val height = barY + barH + vGap + denP.height
        val axisY = barY + barH / 2

        layout(width, height, alignmentLines = mapOf(MathAxis to axisY)) {
            numP.placeRelative((width - numP.width) / 2, 0)
            barP.placeRelative(0, barY)
            denP.placeRelative((width - denP.width) / 2, barY + barH + vGap)
        }
    }
}

/**
 * Draws the radical hook and overbar using a measured child [Canvas] sized directly from the
 * exact measured `degree` and `radicand`, guaranteeing zero collision between degree and hook.
 */
@Composable
private fun RadicalAxisLayout(
    strokeColor: Color,
    scale: Float,
    nodeTag: String,
    onInspectBounds: ((String, Rect) -> Unit)?,
    degree: (@Composable () -> Unit)?,
    radicand: @Composable () -> Unit,
) {
    val hookWidthDp = (14f * scale).coerceAtLeast(11f).dp
    val topBarPadDp = (4.5f * scale).coerceAtLeast(3f).dp
    val strokeWidthDp = (1.6f * scale).coerceAtLeast(1.2f).dp

    Layout(
        content = {
            Box(Modifier.reportBounds("root_deg:$nodeTag", onInspectBounds)) { degree?.invoke() }
            Box(
                Modifier
                    .padding(end = 3.dp)
                    .reportBounds("root_rad:$nodeTag", onInspectBounds),
            ) { radicand() }
            // Child 2: exact radical Canvas spanning from hook start to right edge of radicand
            Canvas(Modifier) {
                val strokePx = strokeWidthDp.toPx()
                val hookW = hookWidthDp.toPx()
                val topY = strokePx * 0.9f
                val h = size.height
                val path = Path().apply {
                    moveTo(1f, h * 0.56f)
                    lineTo(hookW * 0.30f, h * 0.48f)
                    lineTo(hookW * 0.58f, h - strokePx)
                    lineTo(hookW, topY)
                    lineTo(size.width, topY)
                }
                drawPath(
                    path = path,
                    color = strokeColor,
                    style = Stroke(width = strokePx, cap = StrokeCap.Round, join = StrokeJoin.Round),
                )
            }
        },
        modifier = Modifier
            .padding(horizontal = 2.dp)
            .reportBounds("root:$nodeTag", onInspectBounds),
    ) { measurables, constraints ->
        val loose = constraints.copy(minWidth = 0, minHeight = 0)
        val degP = measurables[0].measure(loose)
        val radP = measurables[1].measure(loose)
        val hookPx = hookWidthDp.roundToPx()
        val topPadPx = topBarPadDp.roundToPx() + strokeWidthDp.roundToPx()

        // Degree sits cleanly to the left of the radical diagonal check, never overlapping the radicand
        val degOffsetX = if (degree != null) (degP.width - (hookPx * 0.32f).roundToInt()).coerceAtLeast(0) else 0
        val radX = degOffsetX + hookPx + 2
        val radY = maxOf(topPadPx, if (degree != null) (degP.height * 0.35f).roundToInt() else topPadPx)
        val radicalW = hookPx + 2 + radP.width
        val radicalH = radP.height + topPadPx
        val canvasP = measurables[2].measure(Constraints.fixed(width = radicalW, height = radicalH))

        val totalWidth = degOffsetX + radicalW
        val totalHeight = radY + radP.height
        val radAxis = radP.mathAxisOrCenter()

        layout(totalWidth, totalHeight, alignmentLines = mapOf(MathAxis to radY + radAxis)) {
            canvasP.placeRelative(degOffsetX, radY - topPadPx)
            if (degree != null) {
                val degY = (radY - topPadPx + (radicalH * 0.44f).roundToInt() - degP.height).coerceAtLeast(0)
                degP.placeRelative(0, degY)
            }
            radP.placeRelative(radX, radY)
        }
    }
}

@Composable
private fun DelimitedBox(
    strokeColor: Color,
    isAbs: Boolean,
    content: @Composable () -> Unit,
) {
    val sidePad = if (isAbs) 6.dp else 8.dp
    Layout(
        content = content,
        modifier = Modifier
            .padding(horizontal = 1.dp)
            .drawBehind {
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
            },
    ) { measurables, constraints ->
        val padX = sidePad.roundToPx()
        val padY = 1.dp.roundToPx()
        val innerP = measurables.first().measure(constraints.copy(minWidth = 0, minHeight = 0))
        val axis = innerP.mathAxisOrCenter()
        layout(
            width = innerP.width + padX * 2,
            height = innerP.height + padY * 2,
            alignmentLines = mapOf(MathAxis to padY + axis),
        ) {
            innerP.placeRelative(padX, padY)
        }
    }
}
