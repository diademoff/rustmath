package org.rustmath.ui.math

import androidx.compose.foundation.ScrollState
import androidx.compose.foundation.interaction.DragInteraction
import androidx.compose.runtime.Composable
import androidx.compose.runtime.LaunchedEffect
import androidx.compose.runtime.remember
import androidx.compose.runtime.snapshotFlow
import androidx.compose.ui.platform.LocalDensity
import androidx.compose.ui.unit.dp
import kotlinx.coroutines.CancellationException
import kotlinx.coroutines.CoroutineScope
import kotlinx.coroutines.currentCoroutineContext
import kotlinx.coroutines.flow.distinctUntilChanged
import kotlinx.coroutines.isActive
import kotlinx.coroutines.launch
import org.rustmath.editor.model.Cursor
import org.rustmath.ui.motion.FluidMotion
import org.rustmath.ui.motion.LocalMotionScale
import kotlin.math.abs

private val CARET_SCROLL_MARGIN = 48.dp

internal fun ScrollState.nudgeAtDragEdge(
    viewX: Float,
    viewportWidthPx: Int,
    edgeZonePx: Float,
    scope: CoroutineScope,
) {
    if (maxValue <= 0 || viewportWidthPx <= 0) return
    // Fixed-step horizontal edge nudge per pointer move keeps drag-and-drop predictable.
    val delta = when {
        viewX > viewportWidthPx - edgeZonePx -> 24
        viewX < edgeZonePx -> -24
        else -> return
    }
    scope.launch { scrollTo((value + delta).coerceIn(0, maxValue)) }
}

@Composable
internal fun CaretAutoScrollEffect(
    cursor: Cursor,
    caretMap: CaretMap,
    scrollState: ScrollState,
    viewportWidthPx: Int,
    hPadPx: Float,
) {
    val scrollMarginPx = with(LocalDensity.current) { CARET_SCROLL_MARGIN.toPx() }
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

    val motion = LocalMotionScale.current > 0f
    LaunchedEffect(cursor, viewportWidthPx, caretMap, scrollState, motion) {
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
                        if (motion) scrollState.animateScrollTo(target, FluidMotion.HeaderChrome.float())
                        else scrollState.scrollTo(target)
                    } catch (ce: CancellationException) {
                        if (!currentCoroutineContext().isActive) throw ce
                    }
                }
            }
    }
}

private class UserDragState {
    var dragging: Boolean = false
}
