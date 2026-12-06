package org.rustmath.ui.math

import androidx.compose.foundation.background
import androidx.compose.foundation.border
import androidx.compose.foundation.clickable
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
import androidx.compose.runtime.remember
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.draw.clip
import androidx.compose.ui.draw.drawBehind
import androidx.compose.ui.geometry.Offset
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.graphics.StrokeCap
import androidx.compose.ui.layout.Layout
import androidx.compose.ui.layout.MeasurePolicy
import androidx.compose.ui.semantics.Role
import androidx.compose.ui.semantics.contentDescription
import androidx.compose.ui.semantics.semantics
import androidx.compose.ui.text.font.FontWeight
import androidx.compose.ui.unit.TextUnit
import androidx.compose.ui.unit.dp
import androidx.compose.ui.unit.sp
import org.rustmath.editor.engine.EditorCommand
import org.rustmath.editor.engine.NodeTarget
import org.rustmath.editor.model.BinomKind
import org.rustmath.editor.model.MathNode
import org.rustmath.editor.model.SlotPath
import org.rustmath.model.LocaleDto

/**
 * Renders combinatorial `Binom` (`0 = n`, `1 = k`):
 * - RU locale: `C_n^k` (CHOOSE) / `A_n^k` (PERMUTATION)
 * - EN locale: `_n C_k` (CHOOSE) / `_n P_k` (PERMUTATION)
 */
@Composable
internal fun BinomNodeView(
    node: MathNode.Binom,
    parentPath: SlotPath,
    nodeIndex: Int,
    depth: Int,
    scriptLevel: Int,
    fontSize: TextUnit,
    nodeTag: String,
    ctx: FormulaRenderContext,
) {
    val nextScript = scriptLevel + 1
    val isRu = ctx.locale == LocaleDto.RU
    val letter = when (node.kind) {
        BinomKind.CHOOSE -> "C"
        BinomKind.PERMUTATION -> if (isRu) "A" else "P"
    }
    val nPath = parentPath.child(nodeIndex, 0)
    val kPath = parentPath.child(nodeIndex, 1)

    if (isRu) {
        MathAxisRowLayout(
            modifier = Modifier
                .padding(horizontal = 2.dp)
                .reportBounds("binom:$nodeTag", ctx.onInspectBounds),
        ) {
            Text(
                text = letter,
                color = ctx.textColor,
                fontSize = fontSize,
                lineHeight = (fontSize.value * 1.2f).sp,
                fontWeight = FontWeight.Medium,
            )
            Column(
                verticalArrangement = Arrangement.spacedBy(2.dp),
                modifier = Modifier.padding(start = 1.dp),
            ) {
                MathRowView(node.k, kPath, depth, ctx, scriptLevel = nextScript)
                MathRowView(node.n, nPath, depth, ctx, scriptLevel = nextScript)
            }
        }
    } else {
        MathAxisRowLayout(
            modifier = Modifier
                .padding(horizontal = 2.dp)
                .reportBounds("binom:$nodeTag", ctx.onInspectBounds),
        ) {
            Box(modifier = Modifier.padding(top = (fontSize.value * 0.34f).dp, end = 1.dp)) {
                MathRowView(node.n, nPath, depth, ctx, scriptLevel = nextScript)
            }
            Text(
                text = letter,
                color = ctx.textColor,
                fontSize = fontSize,
                lineHeight = (fontSize.value * 1.2f).sp,
                fontWeight = FontWeight.Medium,
            )
            Box(modifier = Modifier.padding(top = (fontSize.value * 0.34f).dp, start = 1.dp)) {
                MathRowView(node.k, kPath, depth, ctx, scriptLevel = nextScript)
            }
        }
    }
}

/**
 * Renders a 2D [MathNode.MatrixNode] with aligned columns, crisp square brackets, and
 * optional editable `+` row/column pills excluded from `CaretMap`.
 */
@Composable
internal fun MatrixNodeView(
    node: MathNode.MatrixNode,
    parentPath: SlotPath,
    nodeIndex: Int,
    nextDepth: Int,
    scriptLevel: Int,
    nodeTag: String,
    ctx: FormulaRenderContext,
) {
    val showPills = ctx.editable && ctx.onStructureAction != null
    val canAddRow = showPills && node.rowCount < MathNode.MatrixNode.MAX_DIM
    val canAddCol = showPills && node.colCount < MathNode.MatrixNode.MAX_DIM

    Column(
        horizontalAlignment = Alignment.CenterHorizontally,
        modifier = Modifier
            .padding(horizontal = 3.dp)
            .reportBounds("mat:$nodeTag", ctx.onInspectBounds),
    ) {
        Row(verticalAlignment = Alignment.CenterVertically) {
            MatrixBracketGrid(
                rowCount = node.rowCount,
                colCount = node.colCount,
                strokeColor = ctx.textColor,
            ) {
                for (r in 0 until node.rowCount) {
                    for (c in 0 until node.colCount) {
                        val slotIdx = node.slotIndexOf(r, c)
                        MathRowView(
                            row = node.rows[r][c],
                            path = parentPath.child(nodeIndex, slotIdx),
                            depth = nextDepth,
                            ctx = ctx,
                            scriptLevel = scriptLevel,
                        )
                    }
                }
            }
            if (canAddCol) {
                Spacer(Modifier.width(4.dp))
                CanvasAddPill(
                    contentDesc = ctx.addColumnLabel,
                    tag = "add_col:$nodeTag",
                    onInspectBounds = ctx.onInspectBounds,
                    onClick = { ctx.onStructureAction?.invoke(EditorCommand.AddMatrixCol(NodeTarget(parentPath, nodeIndex))) },
                )
            }
        }
        if (canAddRow) {
            Spacer(Modifier.height(4.dp))
            CanvasAddPill(
                contentDesc = ctx.addRowLabel,
                tag = "add_row:$nodeTag",
                onInspectBounds = ctx.onInspectBounds,
                onClick = { ctx.onStructureAction?.invoke(EditorCommand.AddMatrixRow(NodeTarget(parentPath, nodeIndex))) },
            )
        }
    }
}

@Composable
private fun MatrixBracketGrid(
    rowCount: Int,
    colCount: Int,
    strokeColor: Color,
    content: @Composable () -> Unit,
) {
    val policy = remember(rowCount, colCount) {
        MeasurePolicy { measurables, constraints ->
            val loose = constraints.copy(minWidth = 0, minHeight = 0)
            val cells = measurables.map { it.measure(loose) }
            val colGap = 10.dp.roundToPx()
            val rowGap = 6.dp.roundToPx()
            val bracketPadX = 9.dp.roundToPx()
            val padY = 4.dp.roundToPx()

            val colWidths = IntArray(colCount)
            val rowHeights = IntArray(rowCount)
            for (r in 0 until rowCount) {
                for (c in 0 until colCount) {
                    val p = cells.getOrNull(r * colCount + c) ?: continue
                    colWidths[c] = maxOf(colWidths[c], p.width)
                    rowHeights[r] = maxOf(rowHeights[r], p.height)
                }
            }

            val gridW = colWidths.sum() + (colCount - 1).coerceAtLeast(0) * colGap
            val gridH = rowHeights.sum() + (rowCount - 1).coerceAtLeast(0) * rowGap
            val totalW = gridW + bracketPadX * 2
            val totalH = gridH + padY * 2

            layout(totalW, totalH, alignmentLines = mapOf(MathAxis to totalH / 2)) {
                var y = padY
                for (r in 0 until rowCount) {
                    var x = bracketPadX
                    for (c in 0 until colCount) {
                        val p = cells.getOrNull(r * colCount + c)
                        if (p != null) {
                            val cellX = x + (colWidths[c] - p.width) / 2
                            val cellY = y + (rowHeights[r] - p.height) / 2
                            p.placeRelative(cellX, cellY)
                        }
                        x += colWidths[c] + colGap
                    }
                    y += rowHeights[r] + rowGap
                }
            }
        }
    }

    Layout(
        content = content,
        measurePolicy = policy,
        modifier = Modifier.drawBehind {
            val stroke = 1.7.dp.toPx()
            val hook = 5.dp.toPx()
            val inset = 2.dp.toPx()
            val w = size.width
            val h = size.height
            // Left square bracket `[`
            drawLine(strokeColor, Offset(inset, inset), Offset(inset, h - inset), stroke, StrokeCap.Round)
            drawLine(strokeColor, Offset(inset, inset), Offset(inset + hook, inset), stroke, StrokeCap.Round)
            drawLine(strokeColor, Offset(inset, h - inset), Offset(inset + hook, h - inset), stroke, StrokeCap.Round)
            // Right square bracket `]`
            drawLine(strokeColor, Offset(w - inset, inset), Offset(w - inset, h - inset), stroke, StrokeCap.Round)
            drawLine(strokeColor, Offset(w - inset - hook, inset), Offset(w - inset, inset), stroke, StrokeCap.Round)
            drawLine(strokeColor, Offset(w - inset - hook, h - inset), Offset(w - inset, h - inset), stroke, StrokeCap.Round)
        },
    )
}

/**
 * Unobtrusive editable canvas `+` pill for appending rows/columns on `SystemNode` and `MatrixNode`.
 * Intentionally excluded from `CaretMap` and never rendered in read-only mode.
 */
@Composable
internal fun CanvasAddPill(
    contentDesc: String,
    tag: String,
    onInspectBounds: ((String, androidx.compose.ui.geometry.Rect) -> Unit)?,
    onClick: () -> Unit,
) {
    val bg = MaterialTheme.colorScheme.surfaceContainerHigh
    val border = MaterialTheme.colorScheme.outlineVariant
    val fg = MaterialTheme.colorScheme.primary
    Box(
        contentAlignment = Alignment.Center,
        modifier = Modifier
            .defaultMinSize(minWidth = 22.dp, minHeight = 20.dp)
            .clip(RoundedCornerShape(6.dp))
            .background(bg)
            .border(1.dp, border, RoundedCornerShape(6.dp))
            .clickable(role = Role.Button, onClick = onClick)
            .semantics { contentDescription = contentDesc }
            .reportBounds(tag, onInspectBounds)
            .padding(horizontal = 6.dp, vertical = 1.dp),
    ) {
        Text(
            text = "+",
            color = fg,
            fontSize = 13.sp,
            lineHeight = 14.sp,
            fontWeight = FontWeight.SemiBold,
        )
    }
}
