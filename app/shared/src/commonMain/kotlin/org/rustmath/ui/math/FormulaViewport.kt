package org.rustmath.ui.math

import androidx.compose.foundation.ScrollState
import androidx.compose.foundation.gestures.detectTapGestures
import androidx.compose.foundation.horizontalScroll
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.BoxScope
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.offset
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.rememberScrollState
import androidx.compose.material3.MaterialTheme
import androidx.compose.runtime.Composable
import androidx.compose.runtime.LaunchedEffect
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableFloatStateOf
import androidx.compose.runtime.mutableIntStateOf
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.remember
import androidx.compose.runtime.rememberCoroutineScope
import androidx.compose.runtime.rememberUpdatedState
import androidx.compose.runtime.setValue
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.geometry.Offset
import androidx.compose.ui.geometry.Rect
import androidx.compose.ui.input.pointer.pointerInput
import androidx.compose.ui.layout.LayoutCoordinates
import androidx.compose.ui.layout.onGloballyPositioned
import androidx.compose.ui.layout.onSizeChanged
import androidx.compose.ui.platform.LocalDensity
import androidx.compose.ui.unit.IntOffset
import androidx.compose.ui.unit.TextUnit
import androidx.compose.ui.unit.dp
import androidx.compose.ui.unit.sp
import org.rustmath.editor.engine.EditorCommand
import org.rustmath.editor.model.ContextCapabilities
import org.rustmath.editor.model.Cursor
import org.rustmath.editor.model.NormalizedRange
import org.rustmath.editor.model.RowNode
import org.rustmath.editor.model.Selection
import org.rustmath.editor.model.SlotPath
import org.rustmath.editor.model.TreeOps
import org.rustmath.model.LocaleDto
import org.rustmath.ui.MathLayout
import org.rustmath.ui.i18n.UiStrings
import org.rustmath.ui.i18n.uiStringsFor
import org.rustmath.ui.motion.FluidMotion
import org.rustmath.ui.motion.lazyAnimateFloatAsState
import kotlin.math.abs
import kotlin.math.roundToInt

private val VIEWPORT_HORIZONTAL_PADDING = 4.dp
private val VIEWPORT_VERTICAL_PADDING = 8.dp

/**
 * Pure hysteresis font-size controller: shrinks smoothly down to [MIN_FONT_SP] when content width
 * exceeds 95% of the viewport, and grows back only once content shrinks below 70% of the viewport.
 */
object FormulaFontScaler {
    const val BASE_FONT_SP = 30f
    const val MIN_FONT_SP = 18f
    private const val SHRINK_RATIO = 0.95f
    private const val GROW_RATIO = 0.70f
    private const val TARGET_FILL_RATIO = 0.88f

    fun isSettled(measuredAtFontSp: Float, targetFontSp: Float, eps: Float = 0.1f): Boolean =
        abs(measuredAtFontSp - targetFontSp) <= eps

    fun nextFontSp(
        currentFontSp: Float,
        formulaWidthPx: Int,
        viewportWidthPx: Int,
        isEmpty: Boolean,
    ): Float {
        if (isEmpty) return BASE_FONT_SP
        if (viewportWidthPx <= 0 || formulaWidthPx <= 0) return currentFontSp
        val ratio = formulaWidthPx.toFloat() / viewportWidthPx.toFloat()
        return when {
            ratio > SHRINK_RATIO && currentFontSp > MIN_FONT_SP -> {
                val scaled = currentFontSp * (TARGET_FILL_RATIO / ratio)
                scaled.coerceIn(MIN_FONT_SP, currentFontSp)
            }

            ratio < GROW_RATIO && currentFontSp < BASE_FONT_SP -> {
                val scaled = currentFontSp * (TARGET_FILL_RATIO / ratio.coerceAtLeast(0.25f))
                scaled.coerceIn(currentFontSp, BASE_FONT_SP)
            }

            else -> currentFontSp
        }
    }
}

/**
 * Pure auto-scroll target computation keeping [caretLeft..caretRight] inside the visible window
 * with [marginPx] horizontal breathing room.
 */
fun computeCaretScrollTarget(
    caretLeft: Float,
    caretRight: Float,
    scrollValue: Int,
    viewportWidth: Int,
    maxScroll: Int,
    marginPx: Float,
): Int {
    if (viewportWidth <= 0 || maxScroll <= 0) return scrollValue.coerceIn(0, maxScroll.coerceAtLeast(0))
    val visibleLeft = scrollValue.toFloat()
    val visibleRight = (scrollValue + viewportWidth).toFloat()
    val desired = when {
        caretRight + marginPx > visibleRight -> (caretRight + marginPx - viewportWidth).roundToInt()
        caretLeft - marginPx < visibleLeft -> (caretLeft - marginPx).roundToInt()
        else -> scrollValue
    }
    return desired.coerceIn(0, maxScroll)
}

/**
 * Scrollable formula canvas combining [FormulaFontScaler] hysteresis scaling with
 * [CaretMap]-driven caret auto-scroll at any nesting depth.
 */
@Composable
fun FormulaViewport(
    root: RowNode,
    cursor: Cursor,
    selection: Selection,
    highlightEmptySlots: Boolean,
    onTapSlot: (SlotPath, Int) -> Unit,
    onDoubleTapSlot: (SlotPath, Int) -> Unit,
    onLongPressNode: (SlotPath, Int) -> Unit,
    modifier: Modifier = Modifier,
    locale: LocaleDto = LocalFormulaLocale.current,
    capabilities: ContextCapabilities? = null,
    strings: UiStrings = uiStringsFor(locale),
    editorContentDescription: String = strings.formulaEditorLabel,
    addRowLabel: String = strings.addRowLabel,
    addColumnLabel: String = strings.addColumnLabel,
    onBalancedSelect: ((Cursor, Cursor) -> Unit)? = null,
    onMoveRange: ((NormalizedRange, Cursor) -> Unit)? = null,
    onStructureAction: ((EditorCommand) -> Unit)? = null,
    onInspectBounds: ((String, Rect) -> Unit)? = null,
    scrollState: ScrollState = rememberScrollState(),
    caretMap: CaretMap = remember { CaretMap() },
) = MathLayout {
    FormulaViewportLayout(
        root, cursor, selection, modifier, capabilities, strings, onTapSlot,
        onStructureAction, onInspectBounds, scrollState, caretMap,
    ) { sizeModifier, fontSize, onPreview ->
        MathFormulaView(
            root = root,
            baseFontSize = fontSize,
            textColor = MaterialTheme.colorScheme.onSurface,
            editable = true,
            selection = selection,
            highlightEmptySlots = highlightEmptySlots,
            caretMap = caretMap,
            locale = locale,
            editorContentDescription = editorContentDescription,
            addRowLabel = addRowLabel,
            addColumnLabel = addColumnLabel,
            onTapSlot = onTapSlot,
            onDoubleTapSlot = onDoubleTapSlot,
            onLongPressNode = onLongPressNode,
            onBalancedSelect = onBalancedSelect,
            onMoveRange = onMoveRange,
            onDragDropPreview = onPreview,
            onStructureAction = onStructureAction,
            onInspectBounds = onInspectBounds,
            modifier = sizeModifier,
        )
    }
}

@Composable
private fun FormulaViewportLayout(
    root: RowNode,
    cursor: Cursor,
    selection: Selection,
    modifier: Modifier,
    capabilities: ContextCapabilities?,
    strings: UiStrings,
    onTapSlot: (SlotPath, Int) -> Unit,
    onStructureAction: ((EditorCommand) -> Unit)?,
    onInspectBounds: ((String, Rect) -> Unit)?,
    scrollState: ScrollState,
    caretMap: CaretMap,
    content: @Composable (Modifier, TextUnit, (Cursor?, Offset?) -> Unit) -> Unit,
) {
    val density = LocalDensity.current
    val hPadPx = with(density) { VIEWPORT_HORIZONTAL_PADDING.toPx() }
    val edgeZonePx = with(density) { 40.dp.toPx() }
    val scope = rememberCoroutineScope()

    var viewportWidthPx by remember { mutableIntStateOf(0) }
    var dragging by remember { mutableStateOf(false) }
    var measuredWidth by remember { mutableStateOf(MeasuredFormulaWidth(0, FormulaFontScaler.BASE_FONT_SP)) }
    val animatedFontSp = rememberFormulaFontScale(root.isEmpty, measuredWidth, viewportWidthPx)

    val normalized = remember(root, selection) { TreeOps.normalizeSelection(root, selection) }
    val hasToolbar = capabilities != null && onStructureAction != null
    val toolbarHeadroom = if (hasToolbar) (22f + 20f * density.fontScale).dp else 0.dp
    CaretAutoScrollEffect(cursor, caretMap, scrollState, viewportWidthPx, hPadPx)

    // Constant overlay headroom guarantees literal 0.0px layout shift when selection appears or clears.
    Box(modifier = modifier.fillMaxWidth()) {
        Box(
            contentAlignment = Alignment.CenterStart,
            modifier = Modifier
                .fillMaxWidth()
                .padding(top = toolbarHeadroom)
                .onSizeChanged { viewportWidthPx = it.width }
                .viewportBlankTapFallback(root, caretMap, onTapSlot)
                .horizontalScroll(scrollState)
                .padding(vertical = VIEWPORT_VERTICAL_PADDING, horizontal = VIEWPORT_HORIZONTAL_PADDING),
        ) {
            val sizeModifier = Modifier.onSizeChanged { measuredWidth = MeasuredFormulaWidth(it.width, animatedFontSp) }
            content(sizeModifier, animatedFontSp.sp) { _, point ->
                dragging = point != null
                if (point != null) {
                    val viewX = point.x + hPadPx - scrollState.value
                    scrollState.nudgeAtDragEdge(viewX, viewportWidthPx, edgeZonePx, scope)
                }
            }
        }
        SelectionToolbar(
            capabilities, strings, onStructureAction, onInspectBounds, viewportWidthPx,
            visible = !normalized.isEmpty && !dragging,
        ) {
            caretMap.selectionBoundsFor(normalized)?.let { (it.left + it.right) * 0.5f + hPadPx - scrollState.value }
        }
    }
}

@Composable
private fun BoxScope.SelectionToolbar(
    capabilities: ContextCapabilities?,
    strings: UiStrings,
    onCommand: ((EditorCommand) -> Unit)?,
    onInspectBounds: ((String, Rect) -> Unit)?,
    viewportWidthPx: Int,
    visible: Boolean,
    selectionCenter: () -> Float?,
) {
    var toolbarWidthPx by remember { mutableIntStateOf(0) }
    if (!visible || capabilities == null || onCommand == null) return
    FloatingSelectionActionBar(
        capabilities = capabilities,
        strings = strings,
        onCommand = onCommand,
        onInspectBounds = onInspectBounds,
        modifier = Modifier
            .align(Alignment.TopStart)
            .onSizeChanged { toolbarWidthPx = it.width }
            .offset {
                val center = selectionCenter() ?: viewportWidthPx * 0.5f
                val maxOffsetX = (viewportWidthPx - toolbarWidthPx).coerceAtLeast(0)
                IntOffset((center - toolbarWidthPx * 0.5f).roundToInt().coerceIn(0, maxOffsetX), 0)
            },
    )
}

@Composable
private fun Modifier.viewportBlankTapFallback(
    root: RowNode,
    caretMap: CaretMap,
    onTapSlot: (SlotPath, Int) -> Unit,
): Modifier {
    val coordsHolder = remember { CoordsRef() }
    val latestRoot by rememberUpdatedState(root)
    val latestOnTap by rememberUpdatedState(onTapSlot)
    return onGloballyPositioned { coordsHolder.coords = it }.pointerInput(caretMap) {
        // Blank space around a short formula resolves via the exact canvas-local CaretMap.
        detectTapGestures(
            onTap = { point ->
                val src = coordsHolder.coords
                val localPoint = if (src != null) caretMap.canvasLocalPoint(src, point) else null
                val hit = localPoint?.let { caretMap.hitTest(it) } ?: Cursor(SlotPath(), latestRoot.size)
                latestOnTap(hit.path, hit.index)
            },
        )
    }
}

@Composable
private fun rememberFormulaFontScale(
    isEmpty: Boolean,
    measured: MeasuredFormulaWidth,
    viewportWidthPx: Int,
): Float {
    var targetFontSp by remember { mutableFloatStateOf(FormulaFontScaler.BASE_FONT_SP) }
    val animatedFontSp by lazyAnimateFloatAsState(targetFontSp, FluidMotion.NavFade)

    // Evaluate only once `measured.widthPx` was laid out at the settled `targetFontSp` (no 1-frame lag).
    LaunchedEffect(isEmpty, measured, viewportWidthPx) {
        if (!isEmpty && !FormulaFontScaler.isSettled(measured.measuredAtFontSp, targetFontSp)) {
            return@LaunchedEffect
        }
        val next = FormulaFontScaler.nextFontSp(
            currentFontSp = targetFontSp,
            formulaWidthPx = measured.widthPx,
            viewportWidthPx = viewportWidthPx,
            isEmpty = isEmpty,
        )
        if (next != targetFontSp) targetFontSp = next
    }
    return animatedFontSp
}

private data class MeasuredFormulaWidth(
    val widthPx: Int,
    val measuredAtFontSp: Float,
)

private class CoordsRef {
    var coords: LayoutCoordinates? = null
}
