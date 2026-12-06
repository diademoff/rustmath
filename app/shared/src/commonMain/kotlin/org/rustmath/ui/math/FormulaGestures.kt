package org.rustmath.ui.math

import androidx.compose.foundation.gestures.awaitEachGesture
import androidx.compose.foundation.gestures.awaitFirstDown
import androidx.compose.foundation.gestures.waitForUpOrCancellation
import androidx.compose.runtime.Composable
import androidx.compose.runtime.getValue
import androidx.compose.runtime.rememberUpdatedState
import androidx.compose.ui.Modifier
import androidx.compose.ui.geometry.Offset
import androidx.compose.ui.geometry.Rect
import androidx.compose.ui.input.pointer.AwaitPointerEventScope
import androidx.compose.ui.input.pointer.PointerEventTimeoutCancellationException
import androidx.compose.ui.input.pointer.PointerIcon
import androidx.compose.ui.input.pointer.PointerInputChange
import androidx.compose.ui.input.pointer.PointerType
import androidx.compose.ui.input.pointer.pointerHoverIcon
import androidx.compose.ui.input.pointer.pointerInput
import androidx.compose.ui.platform.LocalDensity
import androidx.compose.ui.semantics.contentDescription
import androidx.compose.ui.semantics.onClick
import androidx.compose.ui.semantics.onLongClick
import androidx.compose.ui.semantics.semantics
import androidx.compose.ui.unit.dp
import org.rustmath.editor.engine.MoveRangeOps
import org.rustmath.editor.model.Cursor
import org.rustmath.editor.model.NormalizedRange
import org.rustmath.editor.model.RowNode
import org.rustmath.editor.model.SlotPath

private class TapTracker {
    var lastTapUpUptimeMs: Long = -1L
    var lastTapPos: Offset = Offset.Zero
}

private enum class HandleEnd { START, END }

@Composable
internal fun Modifier.formulaTapGestures(
    editable: Boolean,
    root: RowNode,
    selection: NormalizedRange?,
    caretMap: CaretMap?,
    contentDesc: String,
    onTapSlot: ((SlotPath, Int) -> Unit)?,
    onDoubleTapSlot: ((SlotPath, Int) -> Unit)?,
    onLongPressNode: ((SlotPath, Int) -> Unit)?,
    onBalancedSelect: ((Cursor, Cursor) -> Unit)? = null,
    onMoveRange: ((NormalizedRange, Cursor) -> Unit)? = null,
    onDragDropPreview: ((Cursor?, Offset?) -> Unit)? = null,
    onPointerModeChanged: ((isMouse: Boolean) -> Unit)? = null,
): Modifier {
    if (!editable || caretMap == null || onTapSlot == null) return this
    val latestRoot by rememberUpdatedState(root)
    val latestSelection by rememberUpdatedState(selection)
    val latestOnTap by rememberUpdatedState(onTapSlot)
    val latestOnDoubleTap by rememberUpdatedState(onDoubleTapSlot)
    val latestOnLongPress by rememberUpdatedState(onLongPressNode)
    val latestOnSelect by rememberUpdatedState(onBalancedSelect)
    val latestOnMoveRange by rememberUpdatedState(onMoveRange)
    val latestOnDragPreview by rememberUpdatedState(onDragDropPreview)
    val latestOnPointerMode by rememberUpdatedState(onPointerModeChanged)
    val handleSlopPx = with(LocalDensity.current) { SELECTION_HANDLE_TOUCH_SLOP_DP.dp.toPx() }
    val handleDropPx = with(LocalDensity.current) { (SELECTION_HANDLE_RADIUS_DP * SELECTION_HANDLE_DROP_FACTOR).dp.toPx() }

    return this
        .pointerHoverIcon(PointerIcon.Text)
        .semantics {
            contentDescription = contentDesc
            onClick {
                latestOnTap?.invoke(SlotPath(), latestRoot.size)
                true
            }
            if (latestOnLongPress != null) {
                onLongClick {
                    latestOnTap?.invoke(SlotPath(), latestRoot.size)
                    latestOnLongPress?.invoke(SlotPath(), latestRoot.size)
                    true
                }
            }
        }
        .pointerInput(caretMap) {
            val tracker = TapTracker()
            val doubleTapTimeoutMs = viewConfiguration.doubleTapTimeoutMillis
            val doubleTapSlop = viewConfiguration.touchSlop * 2f
            val longPressTimeoutMs = viewConfiguration.longPressTimeoutMillis
            val touchSlop = viewConfiguration.touchSlop
            awaitEachGesture {
                handleFormulaGesture(
                    tracker = tracker,
                    caretMap = caretMap,
                    doubleTapTimeoutMs = doubleTapTimeoutMs,
                    doubleTapSlop = doubleTapSlop,
                    longPressTimeoutMs = longPressTimeoutMs,
                    touchSlop = touchSlop,
                    handleSlopPx = handleSlopPx,
                    handleDropPx = handleDropPx,
                    rootProvider = { latestRoot },
                    selectionProvider = { latestSelection },
                    onTap = { p, i -> latestOnTap?.invoke(p, i) },
                    onDoubleTap = { latestOnDoubleTap },
                    onLongPress = { latestOnLongPress },
                    onBalancedSelect = { latestOnSelect },
                    onMoveRange = { latestOnMoveRange },
                    onDragPreview = { c, pos -> latestOnDragPreview?.invoke(c, pos) },
                    onPointerMode = { latestOnPointerMode?.invoke(it) },
                )
            }
        }
}

private suspend fun AwaitPointerEventScope.handleFormulaGesture(
    tracker: TapTracker,
    caretMap: CaretMap,
    doubleTapTimeoutMs: Long,
    doubleTapSlop: Float,
    longPressTimeoutMs: Long,
    touchSlop: Float,
    handleSlopPx: Float,
    handleDropPx: Float,
    rootProvider: () -> RowNode,
    selectionProvider: () -> NormalizedRange?,
    onTap: (SlotPath, Int) -> Unit,
    onDoubleTap: () -> ((SlotPath, Int) -> Unit)?,
    onLongPress: () -> ((SlotPath, Int) -> Unit)?,
    onBalancedSelect: () -> ((Cursor, Cursor) -> Unit)?,
    onMoveRange: () -> ((NormalizedRange, Cursor) -> Unit)?,
    onDragPreview: (Cursor?, Offset?) -> Unit,
    onPointerMode: (Boolean) -> Unit,
) {
    val down = awaitFirstDown(requireUnconsumed = false)
    val isMouse = down.type == PointerType.Mouse
    onPointerMode(isMouse)

    val nonEmptySel = selectionProvider()?.takeIf { !it.isEmpty }
    val selCallback = onBalancedSelect()
    val moveCallback = onMoveRange()

    // 1. Touch handle drag when pointer starts on either active teardrop selection handle.
    if (!isMouse && nonEmptySel != null && selCallback != null) {
        val hitHandle = hitTestSelectionHandle(nonEmptySel, caretMap, down.position, handleSlopPx, handleDropPx)
        if (hitHandle != null) {
            down.consume()
            val fixedAnchor = if (hitHandle == HandleEnd.START) {
                Cursor(nonEmptySel.path, nonEmptySel.end)
            } else {
                Cursor(nonEmptySel.path, nonEmptySel.start)
            }
            dragBalancedSelection(caretMap, down.id, fixedAnchor, selCallback)
            return
        }
    }

    // 2. Desktop mouse: direct drag selects via CaretMap (or drags active selection into MoveRange).
    if (isMouse && (selCallback != null || moveCallback != null)) {
        val dragFrom = nonEmptySel?.takeIf { sel ->
            val selBounds = caretMap.selectionBoundsFor(sel)
            selBounds != null && containsWithPadding(selBounds, down.position, 4f)
        }
        val result = awaitMovePastSlopOrUp(down, touchSlop)
        if (result == null) return
        if (result.dragged) {
            tracker.lastTapUpUptimeMs = -1L
            if (dragFrom != null && moveCallback != null) {
                dragMoveRange(caretMap, rootProvider(), dragFrom, result.change, moveCallback, onDragPreview)
            } else if (selCallback != null) {
                val anchor = caretMap.hitTest(down.position) ?: Cursor(SlotPath(), rootProvider().size)
                caretMap.hitTest(result.change.position)?.let { selCallback(anchor, it) }
                dragBalancedSelection(caretMap, down.id, anchor, selCallback)
            }
            return
        }
        commitTapOrDoubleTap(down, result.change, tracker, caretMap, doubleTapTimeoutMs, doubleTapSlop, rootProvider().size, onTap, onDoubleTap)
        return
    }

    // 3. Touch tap / double-tap / long-press (long-press inside selection starts MoveRange drag-and-drop).
    val longPressHandler = onLongPress()
    val up = if (longPressHandler != null) {
        try {
            withTimeout(longPressTimeoutMs) { waitForUpOrCancellation() }
        } catch (_: PointerEventTimeoutCancellationException) {
            tracker.lastTapUpUptimeMs = -1L
            val touchDragFrom = nonEmptySel?.takeIf { sel ->
                val selBounds = caretMap.selectionBoundsFor(sel)
                selBounds != null && containsWithPadding(selBounds, down.position, 10f)
            }
            if (touchDragFrom != null && moveCallback != null) {
                // Require explicit drag past touchSlop before entering MoveRange so stationary long-press still expands selection.
                val moveResult = awaitMovePastSlopOrUp(down, touchSlop)
                if (moveResult?.dragged == true) {
                    dragMoveRange(caretMap, rootProvider(), touchDragFrom, moveResult.change, moveCallback, onDragPreview)
                    return
                }
                if (moveResult != null) {
                    val hit = caretMap.hitTest(down.position) ?: Cursor(SlotPath(), rootProvider().size)
                    onTap(hit.path, hit.index)
                    longPressHandler(hit.path, hit.index)
                }
                return
            }
            val hit = caretMap.hitTest(down.position) ?: Cursor(SlotPath(), rootProvider().size)
            onTap(hit.path, hit.index)
            longPressHandler(hit.path, hit.index)
            consumeUntilAllPointersUp()
            return
        }
    } else {
        waitForUpOrCancellation()
    }
    if (up == null) return
    commitTapOrDoubleTap(down, up, tracker, caretMap, doubleTapTimeoutMs, doubleTapSlop, rootProvider().size, onTap, onDoubleTap)
}

private data class SlopOutcome(val dragged: Boolean, val change: PointerInputChange)

private suspend fun AwaitPointerEventScope.awaitMovePastSlopOrUp(
    down: PointerInputChange,
    touchSlop: Float,
): SlopOutcome? {
    while (true) {
        val event = awaitPointerEvent()
        val change = event.changes.firstOrNull { it.id == down.id } ?: return null
        if (!change.pressed) return SlopOutcome(dragged = false, change = change)
        if ((change.position - down.position).getDistance() > touchSlop) {
            change.consume()
            return SlopOutcome(dragged = true, change = change)
        }
    }
}

private suspend fun AwaitPointerEventScope.dragBalancedSelection(
    caretMap: CaretMap,
    pointerId: androidx.compose.ui.input.pointer.PointerId,
    fixedAnchor: Cursor,
    onBalancedSelect: (Cursor, Cursor) -> Unit,
) {
    while (true) {
        val event = awaitPointerEvent()
        val change = event.changes.firstOrNull { it.id == pointerId } ?: break
        change.consume()
        caretMap.hitTest(change.position)?.let { focus ->
            onBalancedSelect(fixedAnchor, focus)
        }
        if (!change.pressed) break
    }
}

private suspend fun AwaitPointerEventScope.dragMoveRange(
    caretMap: CaretMap,
    root: RowNode,
    from: NormalizedRange,
    initial: PointerInputChange,
    onMoveRange: (NormalizedRange, Cursor) -> Unit,
    onDragPreview: (Cursor?, Offset?) -> Unit,
) {
    val pointerId = initial.id
    var lastValidTarget: Cursor? = resolveValidDrop(root, from, caretMap, initial.position)
    var committed = false
    try {
        onDragPreview(lastValidTarget, initial.position)
        while (true) {
            val event = awaitPointerEvent()
            val change = event.changes.firstOrNull { it.id == pointerId } ?: break
            change.consume()
            val target = resolveValidDrop(root, from, caretMap, change.position)
            lastValidTarget = target
            if (!change.pressed) {
                committed = true
                break
            }
            onDragPreview(target, change.position)
        }
    } finally {
        onDragPreview(null, null)
    }
    val finalTarget = lastValidTarget
    if (committed && finalTarget != null) {
        onMoveRange(from, finalTarget)
    }
}

private fun resolveValidDrop(
    root: RowNode,
    from: NormalizedRange,
    caretMap: CaretMap,
    point: Offset,
): Cursor? {
    val hit = caretMap.hitTest(point) ?: return null
    return if (MoveRangeOps.canDropAt(root, from, hit)) hit else null
}

private fun hitTestSelectionHandle(
    selection: NormalizedRange,
    caretMap: CaretMap,
    point: Offset,
    slopPx: Float,
    dropPx: Float,
): HandleEnd? {
    val startA = caretMap.anchorFor(Cursor(selection.path, selection.start))
    val endA = caretMap.anchorFor(Cursor(selection.path, selection.end))
    val startDist = startA?.let { (point - Offset(it.x, it.yBottom + dropPx)).getDistance() } ?: Float.MAX_VALUE
    val endDist = endA?.let { (point - Offset(it.x, it.yBottom + dropPx)).getDistance() } ?: Float.MAX_VALUE
    val best = minOf(startDist, endDist)
    if (best > slopPx) return null
    return if (startDist <= endDist) HandleEnd.START else HandleEnd.END
}

private fun containsWithPadding(rect: Rect, point: Offset, pad: Float): Boolean =
    point.x >= rect.left - pad &&
        point.x <= rect.right + pad &&
        point.y >= rect.top - pad &&
        point.y <= rect.bottom + pad

private fun commitTapOrDoubleTap(
    down: PointerInputChange,
    up: PointerInputChange,
    tracker: TapTracker,
    caretMap: CaretMap,
    doubleTapTimeoutMs: Long,
    doubleTapSlop: Float,
    rootSize: Int,
    onTap: (SlotPath, Int) -> Unit,
    onDoubleTap: () -> ((SlotPath, Int) -> Unit)?,
) {
    up.consume()
    val hit = caretMap.hitTest(up.position) ?: Cursor(SlotPath(), rootSize)
    val doubleTapHandler = onDoubleTap()
    val elapsedMs = down.uptimeMillis - tracker.lastTapUpUptimeMs
    val isDoubleTap = doubleTapHandler != null &&
        tracker.lastTapUpUptimeMs >= 0L &&
        elapsedMs in 0L..doubleTapTimeoutMs &&
        (up.position - tracker.lastTapPos).getDistance() <= doubleTapSlop

    if (isDoubleTap) {
        tracker.lastTapUpUptimeMs = -1L
        onTap(hit.path, hit.index)
        doubleTapHandler.invoke(hit.path, hit.index)
    } else {
        tracker.lastTapUpUptimeMs = up.uptimeMillis
        tracker.lastTapPos = up.position
        onTap(hit.path, hit.index)
    }
}

private suspend fun AwaitPointerEventScope.consumeUntilAllPointersUp() {
    while (true) {
        val event = awaitPointerEvent()
        event.changes.forEach { it.consume() }
        if (event.changes.none { it.pressed }) break
    }
}
