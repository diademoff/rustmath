package org.rustmath.ui.math

import androidx.compose.foundation.gestures.awaitEachGesture
import androidx.compose.foundation.gestures.awaitFirstDown
import androidx.compose.foundation.gestures.waitForUpOrCancellation
import androidx.compose.runtime.Composable
import androidx.compose.runtime.getValue
import androidx.compose.runtime.rememberUpdatedState
import androidx.compose.ui.Modifier
import androidx.compose.ui.geometry.Offset
import androidx.compose.ui.input.pointer.AwaitPointerEventScope
import androidx.compose.ui.input.pointer.PointerEventTimeoutCancellationException
import androidx.compose.ui.input.pointer.pointerInput
import androidx.compose.ui.semantics.contentDescription
import androidx.compose.ui.semantics.onClick
import androidx.compose.ui.semantics.onLongClick
import androidx.compose.ui.semantics.semantics
import org.rustmath.editor.model.Cursor
import org.rustmath.editor.model.RowNode
import org.rustmath.editor.model.SlotPath

private class TapTracker {
    var lastTapUpUptimeMs: Long = -1L
    var lastTapPos: Offset = Offset.Zero
}

@Composable
internal fun Modifier.formulaTapGestures(
    editable: Boolean,
    root: RowNode,
    caretMap: CaretMap?,
    contentDesc: String,
    onTapSlot: ((SlotPath, Int) -> Unit)?,
    onDoubleTapSlot: ((SlotPath, Int) -> Unit)?,
    onLongPressNode: ((SlotPath, Int) -> Unit)?,
): Modifier {
    if (!editable || caretMap == null || onTapSlot == null) return this
    val latestRoot by rememberUpdatedState(root)
    val latestOnTap by rememberUpdatedState(onTapSlot)
    val latestOnDoubleTap by rememberUpdatedState(onDoubleTapSlot)
    val latestOnLongPress by rememberUpdatedState(onLongPressNode)

    return this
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
            awaitEachGesture {
                handleFormulaGesture(
                    tracker = tracker,
                    caretMap = caretMap,
                    doubleTapTimeoutMs = doubleTapTimeoutMs,
                    doubleTapSlop = doubleTapSlop,
                    longPressTimeoutMs = longPressTimeoutMs,
                    rootSize = { latestRoot.size },
                    onTap = { p, i -> latestOnTap?.invoke(p, i) },
                    onDoubleTap = { latestOnDoubleTap },
                    onLongPress = { latestOnLongPress },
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
    rootSize: () -> Int,
    onTap: (SlotPath, Int) -> Unit,
    onDoubleTap: () -> ((SlotPath, Int) -> Unit)?,
    onLongPress: () -> ((SlotPath, Int) -> Unit)?,
) {
    val down = awaitFirstDown(requireUnconsumed = false)
    val longPressHandler = onLongPress()
    val up = if (longPressHandler != null) {
        try {
            withTimeout(longPressTimeoutMs) { waitForUpOrCancellation() }
        } catch (_: PointerEventTimeoutCancellationException) {
            tracker.lastTapUpUptimeMs = -1L
            val hit = caretMap.hitTest(down.position) ?: Cursor(SlotPath(), rootSize())
            onTap(hit.path, hit.index)
            longPressHandler(hit.path, hit.index)
            // Consume remaining events through release so parent viewport tap fallback never collapses selection.
            consumeUntilAllPointersUp()
            return
        }
    } else {
        waitForUpOrCancellation()
    }
    if (up == null) return
    up.consume()

    val hit = caretMap.hitTest(up.position) ?: Cursor(SlotPath(), rootSize())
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
