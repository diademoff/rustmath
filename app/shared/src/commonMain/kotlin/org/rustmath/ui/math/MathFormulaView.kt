package org.rustmath.ui.math

import androidx.compose.animation.core.Animatable
import androidx.compose.animation.core.tween
import androidx.compose.foundation.layout.Box
import androidx.compose.material3.MaterialTheme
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
import androidx.compose.ui.unit.LayoutDirection
import androidx.compose.ui.unit.TextUnit
import androidx.compose.ui.unit.dp
import androidx.compose.ui.unit.sp
import kotlinx.coroutines.delay
import org.rustmath.editor.engine.EditorCommand
import org.rustmath.editor.model.Cursor
import org.rustmath.editor.model.NormalizedRange
import org.rustmath.editor.model.RowNode
import org.rustmath.editor.model.Selection
import org.rustmath.editor.model.SlotPath
import org.rustmath.editor.model.TreeOps
import org.rustmath.model.LocaleDto
import org.rustmath.ui.i18n.uiStringsFor
import org.rustmath.ui.motion.LocalBackgroundObscured
import org.rustmath.ui.motion.LocalMotionScale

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
    editorContentDescription: String = uiStringsFor(locale).formulaEditorLabel,
    addRowLabel: String = uiStringsFor(locale).addRowLabel,
    addColumnLabel: String = uiStringsFor(locale).addColumnLabel,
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
    val ctx = FormulaRenderContext(
        baseFontSize = baseFontSize,
        textColor = textColor,
        editable = editable,
        selection = normalized,
        highlightEmptySlots = highlightEmptySlots,
        caretMap = if (editable) caretMap else null,
        locale = locale,
        onStructureAction = onStructureAction,
        addRowLabel = addRowLabel,
        addColumnLabel = addColumnLabel,
        onInspectBounds = onInspectBounds,
    )
    val canvasMod = modifier.formulaCanvas(
        root, ctx, editorContentDescription, onTapSlot, onDoubleTapSlot, onLongPressNode,
        onBalancedSelect, onMoveRange, onDragDropPreview,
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
private fun Modifier.formulaCanvas(
    root: RowNode,
    ctx: FormulaRenderContext,
    editorContentDescription: String,
    onTapSlot: ((SlotPath, Int) -> Unit)?,
    onDoubleTapSlot: ((SlotPath, Int) -> Unit)?,
    onLongPressNode: ((SlotPath, Int) -> Unit)?,
    onBalancedSelect: ((Cursor, Cursor) -> Unit)?,
    onMoveRange: ((NormalizedRange, Cursor) -> Unit)?,
    onDragDropPreview: ((Cursor?, Offset?) -> Unit)?,
): Modifier {
    val normalized = ctx.selection
    val activeMap = ctx.caretMap
    var dragDropTarget by remember { mutableStateOf<Cursor?>(null) }
    var isMousePointer by remember { mutableStateOf(false) }
    val activeCursor = if (normalized != null && normalized.isEmpty) {
        Cursor(normalized.path, normalized.start)
    } else {
        null
    }
    PruneCaretMapOnAstChange(activeMap, root)

    val blinkAlpha = rememberCaretBlinkAlpha(activeCursor)
    return this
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
            editable = ctx.editable,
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
    if (activeCursor == null) return { 0f }
    if (LocalMotionScale.current <= 0f || LocalBackgroundObscured.current) return { 1f }
    val alpha = remember { Animatable(1f) }
    LaunchedEffect(activeCursor) {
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
