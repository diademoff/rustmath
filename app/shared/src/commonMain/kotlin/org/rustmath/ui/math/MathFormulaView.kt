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
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.remember
import androidx.compose.runtime.setValue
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
import org.rustmath.editor.analysis.OdeScopeResolver
import org.rustmath.editor.engine.EditorCommand
import org.rustmath.editor.model.Cursor
import org.rustmath.editor.model.MathNode
import org.rustmath.editor.model.NormalizedRange
import org.rustmath.editor.model.RowNode
import org.rustmath.editor.model.Selection
import org.rustmath.editor.model.SlotPath
import org.rustmath.editor.model.TokenKind
import org.rustmath.editor.model.TreeOps
import org.rustmath.model.LocaleDto

/**
 * Recursive 2D mathematical formula renderer with TeX-style [MathAxis] alignment,
 * 3-pass row layout, zero-layout-shift overlay caret/highlights, and [CaretMap] hit-testing.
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
    locale: LocaleDto = LocalFormulaLocale.current,
    editorContentDescription: String = "Math formula editor",
    addRowLabel: String = "Add row",
    addColumnLabel: String = "Add column",
    onTapSlot: ((SlotPath, Int) -> Unit)? = null,
    onDoubleTapSlot: ((SlotPath, Int) -> Unit)? = null,
    onLongPressNode: ((SlotPath, Int) -> Unit)? = null,
    onBalancedSelect: ((Cursor, Cursor) -> Unit)? = null,
    onMoveRange: ((NormalizedRange, Cursor) -> Unit)? = null,
    onDragDropPreview: ((Cursor?, Offset?) -> Unit)? = null,
    onStructureAction: ((EditorCommand) -> Unit)? = null,
    onInspectBounds: ((tag: String, bounds: Rect) -> Unit)? = null,
) {
    val normalized = remember(root, selection, editable) {
        if (editable) TreeOps.normalizeSelection(root, selection) else null
    }
    var dragDropTarget by remember { mutableStateOf<Cursor?>(null) }
    var isMousePointer by remember { mutableStateOf(false) }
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
        locale = locale,
        onStructureAction = onStructureAction,
        addRowLabel = addRowLabel,
        addColumnLabel = addColumnLabel,
        onInspectBounds = onInspectBounds,
    )

    val canvasMod = modifier
        .bindCanvasCoordinates(activeMap)
        .caretOverlay(activeCursor, activeMap, MaterialTheme.colorScheme.primary, blinkAlpha)
        .selectionHandlesAndDropOverlay(
            selection = normalized,
            showTouchHandles = !isMousePointer,
            dragDropTarget = dragDropTarget,
            caretMap = activeMap,
            primaryColor = MaterialTheme.colorScheme.primary,
            dropColor = MaterialTheme.colorScheme.tertiary,
        )
        .formulaTapGestures(
            editable = editable,
            root = root,
            selection = normalized,
            caretMap = activeMap,
            contentDesc = editorContentDescription,
            onTapSlot = onTapSlot,
            onDoubleTapSlot = onDoubleTapSlot,
            onLongPressNode = onLongPressNode,
            onBalancedSelect = onBalancedSelect,
            onMoveRange = onMoveRange,
            onDragDropPreview = { target, point ->
                dragDropTarget = target
                onDragDropPreview?.invoke(target, point)
            },
            onPointerModeChanged = { isMousePointer = it },
        )

    val mathFonts = rememberMathFontSet()
    // Mathematical notation is strictly LTR so layout placement and CaretMap X-coordinates always match.
    CompositionLocalProvider(
        LocalLayoutDirection provides LayoutDirection.Ltr,
        LocalMathFonts provides mathFonts,
    ) {
        Box(modifier = canvasMod) {
            MathRowView(row = root, path = SlotPath(), depth = 0, ctx = ctx)
        }
    }
}

@Composable
private fun PruneCaretMapOnAstChange(caretMap: CaretMap?, root: RowNode) {
    if (caretMap == null) return
    val lastPruned = remember(caretMap) { arrayOfNulls<RowNode>(1) }
    SideEffect {
        if (lastPruned[0] !== root) {
            lastPruned[0] = root
            caretMap.pruneInvalid(root)
        }
    }
}

private fun Modifier.bindCanvasCoordinates(caretMap: CaretMap?): Modifier = if (caretMap != null) {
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
        val caretWidth = 2.dp.toPx()
        val rawH = (anchor.yBottom - anchor.yTop).coerceIn(11.dp.toPx(), 42.dp.toPx())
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
    prevNode: MathNode? = null,
) {
    val scale = FormulaLayoutMetrics.scaleFor(depth, scriptLevel)
    val fontSize = ctx.fontSizeFor(depth, scriptLevel)
    val nextDepth = depth + 1
    val nodeTag = "${pathTag(parentPath)}#$nodeIndex"

    when (node) {
        is MathNode.Token -> TokenNodeView(node, prevNode, fontSize, scale, nodeTag, ctx)
        is MathNode.Fraction -> FractionNodeView(node, parentPath, nodeIndex, nextDepth, scriptLevel, scale, nodeTag, ctx)
        is MathNode.MixedFraction -> MixedFractionNodeView(node, parentPath, nodeIndex, depth, nextDepth, scriptLevel, scale, nodeTag, ctx)
        is MathNode.Sup -> Box(
            modifier = Modifier
                .padding(start = 1.dp, end = 1.dp)
                .reportBounds("sup:$nodeTag", ctx.onInspectBounds),
        ) {
            MathRowView(node.exp, parentPath.child(nodeIndex, 0), depth, ctx, scriptLevel = scriptLevel + 1)
        }

        is MathNode.Sub -> Box(
            modifier = Modifier
                .padding(start = 1.dp, end = 1.dp)
                .reportBounds("sub:$nodeTag", ctx.onInspectBounds),
        ) {
            MathRowView(node.sub, parentPath.child(nodeIndex, 0), depth, ctx, scriptLevel = scriptLevel + 1)
        }

        is MathNode.Root -> RootNodeView(node, parentPath, nodeIndex, depth, scriptLevel, scale, nodeTag, ctx)
        is MathNode.Abs -> DelimitedBox(strokeColor = ctx.textColor, isAbs = true) {
            MathRowView(node.inner, parentPath.child(nodeIndex, 0), depth, ctx, scriptLevel = scriptLevel)
        }

        is MathNode.FuncHead -> FuncHeadView(node, depth, scriptLevel, fontSize, nodeTag, ctx)
        is MathNode.DerivHead -> DerivHeadView(node, parentPath, nodeIndex, depth, nextDepth, scriptLevel, fontSize, nodeTag, ctx)
        is MathNode.LimitHead -> LimitHeadView(node, parentPath, nodeIndex, depth, scriptLevel, fontSize, nodeTag, ctx)
        is MathNode.SigmaHead -> SigmaHeadView(node, parentPath, nodeIndex, depth, scriptLevel, fontSize, nodeTag, ctx)
        is MathNode.Binom -> BinomNodeView(node, parentPath, nodeIndex, depth, scriptLevel, fontSize, nodeTag, ctx)
        is MathNode.MatrixNode -> MatrixNodeView(node, parentPath, nodeIndex, nextDepth, scriptLevel, nodeTag, ctx)
        is MathNode.SystemNode -> SystemNodeView(node, parentPath, nodeIndex, nextDepth, scriptLevel, nodeTag, ctx)
        is MathNode.IntegralNode -> IntegralNodeView(node, parentPath, nodeIndex, depth, scriptLevel, fontSize, ctx)
    }
}

@Composable
private fun RootNodeView(
    node: MathNode.Root,
    parentPath: SlotPath,
    nodeIndex: Int,
    depth: Int,
    scriptLevel: Int,
    scale: Float,
    nodeTag: String,
    ctx: FormulaRenderContext,
) {
    val degPath = parentPath.child(nodeIndex, 0)
    val radPath = parentPath.child(nodeIndex, 1)
    val showDegree = node.degree != null && (!node.degree.isEmpty || ctx.isCursorInSlot(degPath))
    RadicalAxisLayout(
        strokeColor = ctx.textColor,
        scale = scale,
        nodeTag = nodeTag,
        onInspectBounds = ctx.onInspectBounds,
        degree = if (showDegree) {
            { MathRowView(node.degree!!, degPath, depth, ctx, scriptLevel = scriptLevel + 1) }
        } else {
            null
        },
        radicand = { MathRowView(node.radicand, radPath, depth, ctx, scriptLevel = scriptLevel) },
    )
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
        vGapDp = (2.6f * scale).coerceAtLeast(1.8f).dp,
        hPadDp = (5f * scale).coerceAtLeast(3.5f).dp,
        barHeightDp = (1.3f * scale).coerceAtLeast(1.05f).dp,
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
private fun MixedFractionNodeView(
    node: MathNode.MixedFraction,
    parentPath: SlotPath,
    nodeIndex: Int,
    depth: Int,
    nextDepth: Int,
    scriptLevel: Int,
    scale: Float,
    nodeTag: String,
    ctx: FormulaRenderContext,
) {
    val wholePath = parentPath.child(nodeIndex, 0)
    val numPath = parentPath.child(nodeIndex, 1)
    val denPath = parentPath.child(nodeIndex, 2)
    MathAxisRowLayout(
        modifier = Modifier
            .padding(horizontal = 2.dp)
            .reportBounds("mfrac:$nodeTag", ctx.onInspectBounds),
    ) {
        MathRowView(node.whole, wholePath, depth, ctx, scriptLevel = scriptLevel)
        FractionAxisLayout(
            barColor = ctx.textColor,
            vGapDp = (2.4f * scale).coerceAtLeast(1.6f).dp,
            hPadDp = (4.5f * scale).coerceAtLeast(3f).dp,
            barHeightDp = (1.25f * scale).coerceAtLeast(1.05f).dp,
            nodeTag = "${nodeTag}_f",
            numPath = numPath,
            denPath = denPath,
            caretMap = ctx.caretMap,
            onInspectBounds = ctx.onInspectBounds,
            numerator = { MathRowView(node.num, numPath, nextDepth, ctx, scriptLevel = scriptLevel) },
            denominator = { MathRowView(node.den, denPath, nextDepth, ctx, scriptLevel = scriptLevel) },
        )
    }
}

@Composable
private fun TokenNodeView(
    node: MathNode.Token,
    prevNode: MathNode?,
    fontSize: TextUnit,
    scale: Float,
    nodeTag: String,
    ctx: FormulaRenderContext,
) {
    if (node.kind == TokenKind.LPAREN || node.kind == TokenKind.RPAREN) {
        AutoParenGlyph(
            isOpen = node.kind == TokenKind.LPAREN,
            isGhost = false,
            color = ctx.textColor,
            scale = scale,
            modifier = Modifier.reportBounds("tok:$nodeTag:${node.text}", ctx.onInspectBounds),
        )
        return
    }
    val rawDisplay = if (node.kind == TokenKind.OPERATOR) {
        MathNotation.displayOperator(node.text, ctx.locale)
    } else {
        MathTypography.displayConstantGlyph(node.text)
    }
    val displayText = MathTypography.normalizeOperatorGlyph(rawDisplay)
    val isItalicVar = (OdeScopeResolver.isBoundOrFreeVariable(node, ctx.boundVars, ctx.inBoundVarSlot) &&
        displayText.length <= 2) ||
        (node.kind == TokenKind.CONSTANT && MathTypography.isItalicConst(displayText))
    val isUnarySign = node.kind == TokenKind.OPERATOR &&
        (displayText == "−" || displayText == "+" || displayText == "±") &&
        MathTypography.isUnaryPrefixContext(prevNode)
    val fonts = LocalMathFonts.current
    val padMod = when {
        node.kind == TokenKind.RELATION -> Modifier.padding(horizontal = (5.5f * scale).coerceAtLeast(3f).dp)
        isUnarySign -> Modifier.padding(start = 1.dp, end = 0.5.dp)
        node.kind == TokenKind.OPERATOR -> Modifier.padding(horizontal = (3.2f * scale).coerceAtLeast(1.8f).dp)
        node.kind == TokenKind.COMMA -> Modifier.padding(start = 0.5.dp, end = (3.5f * scale).coerceAtLeast(2f).dp)
        node.kind == TokenKind.POSTFIX -> Modifier.padding(start = 0.5.dp, end = 1.dp)
        else -> Modifier.padding(horizontal = 0.5.dp)
    }
    Text(
        text = displayText,
        color = ctx.textColor,
        fontSize = fontSize,
        lineHeight = (fontSize.value * 1.18f).sp,
        fontFamily = if (isItalicVar) fonts.mathItalic else fonts.roman,
        fontStyle = if (isItalicVar) FontStyle.Italic else FontStyle.Normal,
        fontWeight = FontWeight.Normal,
        modifier = padMod.reportBounds("tok:$nodeTag:$displayText", ctx.onInspectBounds),
    )
}
