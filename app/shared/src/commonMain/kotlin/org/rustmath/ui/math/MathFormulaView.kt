package org.rustmath.ui.math

import androidx.compose.animation.core.Animatable
import androidx.compose.animation.core.tween
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.padding
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.runtime.CompositionLocalProvider
import androidx.compose.runtime.LaunchedEffect
import androidx.compose.runtime.SideEffect
import androidx.compose.runtime.remember
import androidx.compose.ui.Modifier
import androidx.compose.ui.draw.drawWithContent
import androidx.compose.ui.geometry.CornerRadius
import androidx.compose.ui.geometry.Offset
import androidx.compose.ui.geometry.Rect
import androidx.compose.ui.geometry.Size
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.layout.onGloballyPositioned
import androidx.compose.ui.layout.onPlaced
import androidx.compose.ui.platform.LocalLayoutDirection
import androidx.compose.ui.text.font.FontFamily
import androidx.compose.ui.text.font.FontStyle
import androidx.compose.ui.text.font.FontWeight
import androidx.compose.ui.unit.LayoutDirection
import androidx.compose.ui.unit.TextUnit
import androidx.compose.ui.unit.dp
import androidx.compose.ui.unit.sp
import kotlinx.coroutines.delay
import org.rustmath.editor.model.Cursor
import org.rustmath.editor.model.MathNode
import org.rustmath.editor.model.RowNode
import org.rustmath.editor.model.Selection
import org.rustmath.editor.model.SlotPath
import org.rustmath.editor.model.TokenKind
import org.rustmath.editor.model.TreeOps

/**
 * Recursive 2D mathematical formula renderer with TeX-style [MathAxis] alignment,
 * zero-layout-shift overlay caret/highlights, and [CaretMap]-driven hit-testing.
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
    caretMap: CaretMap = remember { CaretMap() },
    editorContentDescription: String = "Math formula editor",
    onTapSlot: ((SlotPath, Int) -> Unit)? = null,
    onDoubleTapSlot: ((SlotPath, Int) -> Unit)? = null,
    onLongPressNode: ((SlotPath, Int) -> Unit)? = null,
    onInspectBounds: ((tag: String, bounds: Rect) -> Unit)? = null,
) {
    val normalized = remember(root, selection, editable) {
        if (editable) TreeOps.normalizeSelection(root, selection) else null
    }
    val activeCursor = if (editable && normalized != null && normalized.isEmpty) {
        Cursor(normalized.path, normalized.start)
    } else {
        null
    }
    val activeMap = if (editable) caretMap else null
    PruneCaretMapOnAstChange(activeMap, root)

    val blinkAlpha = rememberCaretBlinkAlpha(activeCursor)
    val ctx = FormulaRenderContext(
        baseFontSize = baseFontSize,
        textColor = textColor,
        editable = editable,
        selection = normalized,
        highlightEmptySlots = highlightEmptySlots,
        caretMap = activeMap,
        onInspectBounds = onInspectBounds,
    )

    val canvasMod = modifier
        .bindCanvasCoordinates(activeMap)
        .caretOverlay(activeCursor, activeMap, MaterialTheme.colorScheme.primary, blinkAlpha)
        .formulaTapGestures(
            editable = editable,
            root = root,
            caretMap = activeMap,
            contentDesc = editorContentDescription,
            onTapSlot = onTapSlot,
            onDoubleTapSlot = onDoubleTapSlot,
            onLongPressNode = onLongPressNode,
        )

    // Mathematical notation is strictly LTR so layout placement and CaretMap X-coordinates always match.
    CompositionLocalProvider(LocalLayoutDirection provides LayoutDirection.Ltr) {
        Box(modifier = canvasMod) {
            MathRowView(row = root, path = SlotPath(), depth = 0, ctx = ctx)
        }
    }
}

@Composable
private fun PruneCaretMapOnAstChange(caretMap: CaretMap?, root: RowNode) {
    if (caretMap == null) return
    val lastPruned = remember(caretMap) { arrayOfNulls<RowNode>(1) }
    // Prune stale slots only when the AST root changes, never on cursor/selection-only recompositions.
    SideEffect {
        if (lastPruned[0] !== root) {
            lastPruned[0] = root
            caretMap.pruneInvalid(root)
        }
    }
}

private fun Modifier.bindCanvasCoordinates(caretMap: CaretMap?): Modifier = if (caretMap != null) {
    // Capture canvas LayoutCoordinates during both placement and global-position callbacks so
    // child onGloballyPositioned callbacks always see a valid attached canvas reference on Frame 1.
    onPlaced { caretMap.setCanvasCoordinates(it) }
        .onGloballyPositioned { caretMap.setCanvasCoordinates(it) }
} else {
    this
}

@Composable
private fun rememberCaretBlinkAlpha(activeCursor: Cursor?): () -> Float {
    val alpha = remember { Animatable(1f) }
    LaunchedEffect(activeCursor) {
        if (activeCursor == null) {
            alpha.snapTo(0f)
            return@LaunchedEffect
        }
        alpha.snapTo(1f)
        delay(450L)
        while (true) {
            alpha.animateTo(0.15f, tween(durationMillis = 480))
            alpha.animateTo(1f, tween(durationMillis = 480))
        }
    }
    return { alpha.value }
}

private fun Modifier.caretOverlay(
    activeCursor: Cursor?,
    caretMap: CaretMap?,
    primaryColor: Color,
    alphaProvider: () -> Float,
): Modifier {
    if (activeCursor == null || caretMap == null) return this
    return drawWithContent {
        drawContent()
        val anchor = caretMap.anchorFor(activeCursor) ?: return@drawWithContent
        val caretWidth = 2.2.dp.toPx()
        val rawH = (anchor.yBottom - anchor.yTop).coerceIn(16.dp.toPx(), 40.dp.toPx())
        drawRoundRect(
            color = primaryColor.copy(alpha = alphaProvider()),
            topLeft = Offset(anchor.x - caretWidth * 0.5f, anchor.midY - rawH * 0.5f),
            size = Size(caretWidth, rawH),
            cornerRadius = CornerRadius(1.dp.toPx()),
        )
    }
}

@Composable
internal fun MathNodeView(
    node: MathNode,
    parentPath: SlotPath,
    nodeIndex: Int,
    depth: Int,
    scriptLevel: Int,
    ctx: FormulaRenderContext,
) {
    val scale = FormulaLayoutMetrics.scaleFor(depth, scriptLevel)
    val fontSize = ctx.fontSizeFor(depth, scriptLevel)
    val nextDepth = depth + 1
    val nodeTag = "${pathTag(parentPath)}#$nodeIndex"

    when (node) {
        is MathNode.Token -> TokenNodeView(node, fontSize, nodeTag, ctx)
        is MathNode.Fraction -> FractionNodeView(node, parentPath, nodeIndex, nextDepth, scriptLevel, scale, nodeTag, ctx)
        is MathNode.Power -> PowerNodeView(node, parentPath, nodeIndex, depth, scriptLevel, nodeTag, ctx)
        is MathNode.Sqrt -> RadicalAxisLayout(
            strokeColor = ctx.textColor,
            scale = scale,
            nodeTag = nodeTag,
            onInspectBounds = ctx.onInspectBounds,
            degree = null,
            radicand = { MathRowView(node.radicand, parentPath.child(nodeIndex, 0), depth, ctx, scriptLevel = scriptLevel) },
        )

        is MathNode.NthRoot -> RadicalAxisLayout(
            strokeColor = ctx.textColor,
            scale = scale,
            nodeTag = nodeTag,
            onInspectBounds = ctx.onInspectBounds,
            degree = { MathRowView(node.degree, parentPath.child(nodeIndex, 0), depth, ctx, scriptLevel = scriptLevel + 1) },
            radicand = { MathRowView(node.radicand, parentPath.child(nodeIndex, 1), depth, ctx, scriptLevel = scriptLevel) },
        )

        is MathNode.Abs -> DelimitedBox(strokeColor = ctx.textColor, isAbs = true) {
            MathRowView(node.inner, parentPath.child(nodeIndex, 0), depth, ctx, scriptLevel = scriptLevel)
        }

        is MathNode.Parens -> DelimitedBox(strokeColor = ctx.textColor, isAbs = false) {
            MathRowView(node.inner, parentPath.child(nodeIndex, 0), depth, ctx, scriptLevel = scriptLevel)
        }

        is MathNode.FuncCall -> FuncCallNodeView(node, parentPath, nodeIndex, depth, scriptLevel, fontSize, ctx)
        is MathNode.SystemNode -> SystemNodeView(node, parentPath, nodeIndex, nextDepth, scriptLevel, nodeTag, ctx)
        is MathNode.DerivNode -> DerivNodeView(node, parentPath, nodeIndex, depth, nextDepth, scriptLevel, fontSize, nodeTag, ctx)
        is MathNode.LimitNode -> LimitNodeView(node, parentPath, nodeIndex, depth, scriptLevel, fontSize, ctx)
        is MathNode.IntegralNode -> IntegralNodeView(node, parentPath, nodeIndex, depth, scriptLevel, fontSize, ctx)
    }
}

@Composable
private fun FractionNodeView(
    node: MathNode.Fraction,
    parentPath: SlotPath,
    nodeIndex: Int,
    nextDepth: Int,
    scriptLevel: Int,
    scale: Float,
    nodeTag: String,
    ctx: FormulaRenderContext,
) {
    val numPath = parentPath.child(nodeIndex, 0)
    val denPath = parentPath.child(nodeIndex, 1)
    FractionAxisLayout(
        barColor = ctx.textColor,
        vGapDp = (3.5f * scale).coerceAtLeast(2f).dp,
        hPadDp = (6f * scale).coerceAtLeast(4f).dp,
        barHeightDp = (1.6f * scale).coerceAtLeast(1.2f).dp,
        nodeTag = nodeTag,
        numPath = numPath,
        denPath = denPath,
        caretMap = ctx.caretMap,
        onInspectBounds = ctx.onInspectBounds,
        numerator = { MathRowView(node.num, numPath, nextDepth, ctx, scriptLevel = scriptLevel) },
        denominator = { MathRowView(node.den, denPath, nextDepth, ctx, scriptLevel = scriptLevel) },
    )
}

@Composable
private fun TokenNodeView(
    node: MathNode.Token,
    fontSize: TextUnit,
    nodeTag: String,
    ctx: FormulaRenderContext,
) {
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
        color = ctx.textColor,
        fontSize = fontSize,
        lineHeight = (fontSize.value * 1.2f).sp,
        fontFamily = if (isItalicVar) FontFamily.Serif else FontFamily.SansSerif,
        fontStyle = if (isItalicVar) FontStyle.Italic else FontStyle.Normal,
        fontWeight = if (isOpOrRel) FontWeight.Normal else FontWeight.Medium,
        modifier = Modifier
            .padding(horizontal = hPad)
            .reportBounds("tok:$nodeTag:${node.text}", ctx.onInspectBounds),
    )
}
