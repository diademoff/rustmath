package org.rustmath.ui.math

import androidx.compose.animation.core.animateFloatAsState
import androidx.compose.animation.core.tween
import androidx.compose.foundation.ScrollState
import androidx.compose.foundation.gestures.detectTapGestures
import androidx.compose.foundation.horizontalScroll
import androidx.compose.foundation.interaction.DragInteraction
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.fillMaxWidth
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
import androidx.compose.runtime.rememberUpdatedState
import androidx.compose.runtime.setValue
import androidx.compose.runtime.snapshotFlow
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.input.pointer.pointerInput
import androidx.compose.ui.layout.LayoutCoordinates
import androidx.compose.ui.layout.onGloballyPositioned
import androidx.compose.ui.layout.onSizeChanged
import androidx.compose.ui.platform.LocalDensity
import androidx.compose.ui.unit.dp
import androidx.compose.ui.unit.sp
import kotlinx.coroutines.CancellationException
import kotlinx.coroutines.currentCoroutineContext
import kotlinx.coroutines.flow.distinctUntilChanged
import kotlinx.coroutines.isActive
import org.rustmath.editor.engine.EditorCommand
import org.rustmath.editor.model.Cursor
import org.rustmath.editor.model.RowNode
import org.rustmath.editor.model.Selection
import org.rustmath.editor.model.SlotPath
import org.rustmath.model.LocaleDto
import kotlin.math.abs
import kotlin.math.roundToInt

private val VIEWPORT_HORIZONTAL_PADDING = 4.dp
private val VIEWPORT_VERTICAL_PADDING = 8.dp
private val CARET_SCROLL_MARGIN = 48.dp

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
    editorContentDescription: String = "Math formula editor",
    addRowLabel: String = "Add row",
    addColumnLabel: String = "Add column",
    onStructureAction: ((EditorCommand) -> Unit)? = null,
    scrollState: ScrollState = rememberScrollState(),
    caretMap: CaretMap = remember { CaretMap() },
) {
    val density = LocalDensity.current
    val scrollMarginPx = with(density) { CARET_SCROLL_MARGIN.toPx() }
    val hPadPx = with(density) { VIEWPORT_HORIZONTAL_PADDING.toPx() }
    val coordsHolder = remember { CoordsRef() }

    var viewportWidthPx by remember { mutableIntStateOf(0) }
    var measuredWidth by remember { mutableStateOf(MeasuredFormulaWidth(0, FormulaFontScaler.BASE_FONT_SP)) }
    val animatedFontSp = rememberFormulaFontScale(root.isEmpty, measuredWidth, viewportWidthPx)

    CaretAutoScrollEffect(cursor, caretMap, scrollState, viewportWidthPx, hPadPx, scrollMarginPx)

    Box(
        contentAlignment = Alignment.CenterStart,
        modifier = modifier
            .fillMaxWidth()
            .onSizeChanged { viewportWidthPx = it.width }
            .onGloballyPositioned { coordsHolder.coords = it }
            .viewportBlankTapFallback(root, caretMap, coordsHolder, onTapSlot)
            .horizontalScroll(scrollState)
            .padding(vertical = VIEWPORT_VERTICAL_PADDING, horizontal = VIEWPORT_HORIZONTAL_PADDING),
    ) {
        MathFormulaView(
            root = root,
            baseFontSize = animatedFontSp.sp,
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
            onStructureAction = onStructureAction,
            modifier = Modifier.onSizeChanged { measuredWidth = MeasuredFormulaWidth(it.width, animatedFontSp) },
        )
    }
}

@Composable
private fun Modifier.viewportBlankTapFallback(
    root: RowNode,
    caretMap: CaretMap,
    coordsHolder: CoordsRef,
    onTapSlot: (SlotPath, Int) -> Unit,
): Modifier {
    val latestRoot by rememberUpdatedState(root)
    val latestOnTap by rememberUpdatedState(onTapSlot)
    return pointerInput(caretMap) {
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
    val animatedFontSp by animateFloatAsState(
        targetValue = targetFontSp,
        animationSpec = tween(durationMillis = 120),
        label = "formulaFontScale",
    )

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

@Composable
private fun CaretAutoScrollEffect(
    cursor: Cursor,
    caretMap: CaretMap,
    scrollState: ScrollState,
    viewportWidthPx: Int,
    hPadPx: Float,
    scrollMarginPx: Float,
) {
    // Track only active user drags so programmatic rapid-step scrolls are never dropped.
    val userDragState = remember(scrollState) { UserDragState() }
    LaunchedEffect(scrollState) {
        scrollState.interactionSource.interactions.collect { interaction ->
            when (interaction) {
                is DragInteraction.Start -> userDragState.dragging = true
                is DragInteraction.Stop, is DragInteraction.Cancel -> userDragState.dragging = false
            }
        }
    }

    LaunchedEffect(cursor, viewportWidthPx, caretMap, scrollState) {
        snapshotFlow { caretMap.caretRectFor(cursor) }
            .distinctUntilChanged { a, b ->
                if (a == null || b == null) a == b
                else abs(a.left - b.left) <= 1f && abs(a.right - b.right) <= 1f
            }
            .collect { rect ->
                if (rect == null || userDragState.dragging) return@collect
                val target = computeCaretScrollTarget(
                    caretLeft = rect.left + hPadPx,
                    caretRight = rect.right + hPadPx,
                    scrollValue = scrollState.value,
                    viewportWidth = viewportWidthPx,
                    maxScroll = scrollState.maxValue,
                    marginPx = scrollMarginPx,
                )
                if (target != scrollState.value) {
                    try {
                        scrollState.animateScrollTo(target)
                    } catch (ce: CancellationException) {
                        if (!currentCoroutineContext().isActive) throw ce
                    }
                }
            }
    }
}

private data class MeasuredFormulaWidth(
    val widthPx: Int,
    val measuredAtFontSp: Float,
)

private class UserDragState {
    var dragging: Boolean = false
}

private class CoordsRef {
    var coords: LayoutCoordinates? = null
}
