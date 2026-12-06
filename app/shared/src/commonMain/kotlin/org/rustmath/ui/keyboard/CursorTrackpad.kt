package org.rustmath.ui.keyboard

import androidx.compose.foundation.background
import androidx.compose.foundation.gestures.awaitEachGesture
import androidx.compose.foundation.gestures.awaitFirstDown
import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.Row
import androidx.compose.foundation.layout.fillMaxSize
import androidx.compose.foundation.layout.height
import androidx.compose.foundation.shape.RoundedCornerShape
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.remember
import androidx.compose.runtime.rememberCoroutineScope
import androidx.compose.runtime.rememberUpdatedState
import androidx.compose.runtime.setValue
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.draw.clip
import androidx.compose.ui.hapticfeedback.HapticFeedbackType
import androidx.compose.ui.input.pointer.AwaitPointerEventScope
import androidx.compose.ui.input.pointer.PointerId
import androidx.compose.ui.input.pointer.pointerInput
import androidx.compose.ui.platform.LocalDensity
import androidx.compose.ui.platform.LocalHapticFeedback
import androidx.compose.ui.semantics.CustomAccessibilityAction
import androidx.compose.ui.semantics.Role
import androidx.compose.ui.semantics.contentDescription
import androidx.compose.ui.semantics.customActions
import androidx.compose.ui.semantics.onClick
import androidx.compose.ui.semantics.role
import androidx.compose.ui.semantics.semantics
import androidx.compose.ui.text.font.FontWeight
import androidx.compose.ui.unit.dp
import androidx.compose.ui.unit.sp
import kotlinx.coroutines.CoroutineScope
import kotlinx.coroutines.Job
import kotlinx.coroutines.delay
import kotlinx.coroutines.isActive
import kotlinx.coroutines.launch
import org.rustmath.editor.engine.EditorCommand
import kotlin.math.abs

private const val TRACKPAD_REPEAT_INITIAL_MS = 320L
private const val TRACKPAD_REPEAT_INTERVAL_MS = 85L

/**
 * 2D cursor navigation trackpad (`◀ ↕ ▶`):
 * - Tap left / right half -> single step left / right.
 * - Hold left / right half -> smooth repeating step.
 * - Drag horizontally -> continuous 1D scrubbing (`14.dp` per step).
 * - Drag vertically -> floor elevator between numerator/denominator/exponent/system rows (`22.dp` per step).
 */
@Composable
internal fun CursorTrackpad(
    contentDesc: String,
    onCommand: (EditorCommand) -> Unit,
    modifier: Modifier = Modifier,
) {
    val haptics = LocalHapticFeedback.current
    val scope = rememberCoroutineScope()
    val density = LocalDensity.current
    val stepXPx = with(density) { 14.dp.toPx() }
    val stepYPx = with(density) { 22.dp.toPx() }
    val dragSlopPx = with(density) { 8.dp.toPx() }
    val latestOnCommand by rememberUpdatedState(onCommand)
    var pressed by remember { mutableStateOf(false) }

    val bg = if (pressed) {
        MaterialTheme.colorScheme.secondaryContainer
    } else {
        MaterialTheme.colorScheme.surfaceContainerHigh
    }
    val fg = MaterialTheme.colorScheme.onSurface

    Box(
        contentAlignment = Alignment.Center,
        modifier = modifier
            .height(50.dp)
            .clip(RoundedCornerShape(12.dp))
            .background(bg)
            .semantics {
                contentDescription = contentDesc
                role = Role.Button
                onClick {
                    latestOnCommand(EditorCommand.MoveRight)
                    true
                }
                customActions = listOf(
                    CustomAccessibilityAction("Move left") { latestOnCommand(EditorCommand.MoveLeft); true },
                    CustomAccessibilityAction("Move right") { latestOnCommand(EditorCommand.MoveRight); true },
                    CustomAccessibilityAction("Move up") { latestOnCommand(EditorCommand.MoveUp); true },
                    CustomAccessibilityAction("Move down") { latestOnCommand(EditorCommand.MoveDown); true },
                )
            }
            .pointerInput(stepXPx, stepYPx, dragSlopPx) {
                awaitEachGesture {
                    handleTrackpadGesture(
                        scope = scope,
                        widthPx = size.width.toFloat(),
                        stepXPx = stepXPx,
                        stepYPx = stepYPx,
                        dragSlopPx = dragSlopPx,
                        setPressed = { pressed = it },
                        emit = { cmd ->
                            haptics.performHapticFeedback(HapticFeedbackType.TextHandleMove)
                            latestOnCommand(cmd)
                        },
                    )
                }
            },
    ) {
        Row(
            verticalAlignment = Alignment.CenterVertically,
            horizontalArrangement = Arrangement.SpaceEvenly,
            modifier = Modifier.fillMaxSize(),
        ) {
            Text("◀", color = fg, fontSize = 15.sp, fontWeight = FontWeight.SemiBold)
            Text("↕", color = fg.copy(alpha = 0.65f), fontSize = 15.sp, fontWeight = FontWeight.Medium)
            Text("▶", color = fg, fontSize = 15.sp, fontWeight = FontWeight.SemiBold)
        }
    }
}

private suspend fun AwaitPointerEventScope.handleTrackpadGesture(
    scope: CoroutineScope,
    widthPx: Float,
    stepXPx: Float,
    stepYPx: Float,
    dragSlopPx: Float,
    setPressed: (Boolean) -> Unit,
    emit: (EditorCommand) -> Unit,
) {
    val down = awaitFirstDown(requireUnconsumed = false)
    down.consume()
    setPressed(true)

    val pointerId: PointerId = down.id
    val tapCmd = if (down.position.x < widthPx * 0.5f) EditorCommand.MoveLeft else EditorCommand.MoveRight
    var accX = 0f
    var accY = 0f
    var lastPos = down.position
    var dragged = false
    var repeatFired = false

    val repeatJob: Job = scope.launch {
        delay(TRACKPAD_REPEAT_INITIAL_MS)
        while (isActive) {
            repeatFired = true
            emit(tapCmd)
            delay(TRACKPAD_REPEAT_INTERVAL_MS)
        }
    }

    try {
        while (true) {
            val event = awaitPointerEvent()
            val change = event.changes.firstOrNull { it.id == pointerId } ?: break
            if (!change.pressed) {
                change.consume()
                if (!dragged && !repeatFired) emit(tapCmd)
                break
            }
            val dx = change.position.x - lastPos.x
            val dy = change.position.y - lastPos.y
            lastPos = change.position
            change.consume()

            if (!dragged && (abs(change.position.x - down.position.x) > dragSlopPx || abs(change.position.y - down.position.y) > dragSlopPx)) {
                dragged = true
                repeatJob.cancel()
            }
            if (dragged) {
                accX += dx
                accY += dy
                while (accX >= stepXPx) {
                    emit(EditorCommand.MoveRight)
                    accX -= stepXPx
                }
                while (accX <= -stepXPx) {
                    emit(EditorCommand.MoveLeft)
                    accX += stepXPx
                }
                while (accY >= stepYPx) {
                    emit(EditorCommand.MoveDown)
                    accY -= stepYPx
                }
                while (accY <= -stepYPx) {
                    emit(EditorCommand.MoveUp)
                    accY += stepYPx
                }
            }
        }
    } finally {
        repeatJob.cancel()
        setPressed(false)
    }
}
