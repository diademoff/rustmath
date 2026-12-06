package org.rustmath.ui.keyboard

import androidx.compose.animation.core.Animatable
import androidx.compose.animation.core.tween
import androidx.compose.foundation.background
import androidx.compose.foundation.border
import androidx.compose.foundation.clickable
import androidx.compose.foundation.gestures.awaitEachGesture
import androidx.compose.foundation.gestures.awaitFirstDown
import androidx.compose.foundation.gestures.waitForUpOrCancellation
import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.Row
import androidx.compose.foundation.layout.Spacer
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.height
import androidx.compose.foundation.layout.offset
import androidx.compose.foundation.layout.size
import androidx.compose.foundation.layout.width
import androidx.compose.foundation.shape.CircleShape
import androidx.compose.foundation.shape.RoundedCornerShape
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.runtime.LaunchedEffect
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.remember
import androidx.compose.runtime.rememberCoroutineScope
import androidx.compose.runtime.rememberUpdatedState
import androidx.compose.runtime.setValue
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.draw.clip
import androidx.compose.ui.geometry.Rect
import androidx.compose.ui.hapticfeedback.HapticFeedbackType
import androidx.compose.ui.input.pointer.PointerEventTimeoutCancellationException
import androidx.compose.ui.input.pointer.pointerInput
import androidx.compose.ui.layout.onGloballyPositioned
import androidx.compose.ui.layout.positionInRoot
import androidx.compose.ui.platform.LocalHapticFeedback
import androidx.compose.ui.semantics.Role
import androidx.compose.ui.semantics.contentDescription
import androidx.compose.ui.semantics.onClick
import androidx.compose.ui.semantics.role
import androidx.compose.ui.semantics.semantics
import androidx.compose.ui.text.font.FontWeight
import androidx.compose.ui.unit.IntOffset
import androidx.compose.ui.unit.dp
import androidx.compose.ui.unit.sp
import androidx.compose.ui.unit.toSize
import kotlinx.coroutines.delay
import kotlinx.coroutines.isActive
import kotlinx.coroutines.launch
import org.rustmath.editor.engine.EditorCommand
import org.rustmath.editor.headless.KeyboardTab
import org.rustmath.editor.model.InputValidation
import org.rustmath.ui.i18n.UiStrings
import kotlin.math.roundToInt

private const val BS_INITIAL_DELAY_MS = 360L
private const val BS_SLOW_REPEAT_MS = 95L
private const val BS_FAST_REPEAT_MS = 45L
private const val BS_ACCEL_THRESHOLD = 6

/**
 * Fixed-weight bottom control row (`1 / 1 / 2 / 1 / 1`, height `50.dp`) shared across all 3 sheets.
 */
@Composable
internal fun KeyboardControlRow(
    sheetState: KeyboardSheetState,
    validation: InputValidation,
    enterShakeTick: Int,
    strings: UiStrings,
    onSheetKeyTap: (KeyboardTab, Long) -> Unit,
    onSheetKeyLongPress: (KeyboardTab) -> Unit,
    onCommand: (EditorCommand) -> Unit,
    onEnterAction: () -> Unit,
    modifier: Modifier = Modifier,
    onInspectKeyBounds: ((String, Rect) -> Unit)? = null,
) {
    fun Modifier.reportKey(tag: String): Modifier = if (onInspectKeyBounds != null) {
        onGloballyPositioned { c -> if (c.isAttached) onInspectKeyBounds(tag, Rect(c.positionInRoot(), c.size.toSize())) }
    } else {
        this
    }

    Row(
        horizontalArrangement = Arrangement.spacedBy(5.dp),
        verticalAlignment = Alignment.CenterVertically,
        modifier = modifier
            .fillMaxWidth()
            .height(50.dp),
    ) {
        PositionalSheetKey(
            ownedSheet = KeyboardTab.FUNCTIONS,
            inactiveLabel = strings.tabFunctions,
            activeReturnLabel = strings.tabMain,
            sheetState = sheetState,
            onTap = { now -> onSheetKeyTap(KeyboardTab.FUNCTIONS, now) },
            onLongPress = { onSheetKeyLongPress(KeyboardTab.FUNCTIONS) },
            modifier = Modifier.weight(1f).reportKey("SHEET_FUNCTIONS"),
        )
        PositionalSheetKey(
            ownedSheet = KeyboardTab.ABC,
            inactiveLabel = strings.tabAbc,
            activeReturnLabel = strings.tabMain,
            sheetState = sheetState,
            onTap = { now -> onSheetKeyTap(KeyboardTab.ABC, now) },
            onLongPress = { onSheetKeyLongPress(KeyboardTab.ABC) },
            modifier = Modifier.weight(1f).reportKey("SHEET_ABC"),
        )
        CursorTrackpad(
            contentDesc = strings.cursorTrackpadLabel,
            onCommand = onCommand,
            modifier = Modifier.weight(2f).reportKey("TRACKPAD"),
        )
        RepeatableBackspaceKey(
            contentDesc = strings.backspaceLabel,
            onBackspace = { onCommand(EditorCommand.Backspace) },
            modifier = Modifier.weight(1f).reportKey("BACKSPACE"),
        )
        ContextualEnterKey(
            hasEmptySlot = validation is InputValidation.Incomplete && validation.firstEmptySlot != null,
            shakeTick = enterShakeTick,
            strings = strings,
            onClick = onEnterAction,
            modifier = Modifier.weight(1f).reportKey("ENTER"),
        )
    }
}

@Composable
private fun PositionalSheetKey(
    ownedSheet: KeyboardTab,
    inactiveLabel: String,
    activeReturnLabel: String,
    sheetState: KeyboardSheetState,
    onTap: (Long) -> Unit,
    onLongPress: () -> Unit,
    modifier: Modifier = Modifier,
) {
    val haptics = LocalHapticFeedback.current
    val isActive = sheetState.activeTab == ownedSheet
    val isLocked = isActive && sheetState.sheetLocked
    val label = if (isActive) activeReturnLabel else inactiveLabel
    val latestOnTap by rememberUpdatedState(onTap)
    val latestOnLongPress by rememberUpdatedState(onLongPress)

    val bg = when {
        isLocked -> MaterialTheme.colorScheme.primaryContainer
        isActive -> MaterialTheme.colorScheme.secondaryContainer
        else -> MaterialTheme.colorScheme.surfaceContainerHigh
    }
    val fg = if (isLocked) MaterialTheme.colorScheme.onPrimaryContainer else MaterialTheme.colorScheme.onSurface

    Box(
        contentAlignment = Alignment.Center,
        modifier = modifier
            .height(50.dp)
            .clip(RoundedCornerShape(12.dp))
            .background(bg)
            .then(
                if (isLocked) Modifier.border(1.5.dp, MaterialTheme.colorScheme.primary, RoundedCornerShape(12.dp))
                else Modifier,
            )
            .semantics {
                contentDescription = label
                role = Role.Button
                onClick {
                    latestOnTap(0L)
                    true
                }
            }
            .pointerInput(ownedSheet) {
                val longPressMs = viewConfiguration.longPressTimeoutMillis
                awaitEachGesture {
                    val down = awaitFirstDown(requireUnconsumed = false)
                    down.consume()
                    val up = try {
                        withTimeout(longPressMs) { waitForUpOrCancellation() }
                    } catch (_: PointerEventTimeoutCancellationException) {
                        haptics.performHapticFeedback(HapticFeedbackType.LongPress)
                        latestOnLongPress()
                        waitForUpOrCancellation()?.consume()
                        return@awaitEachGesture
                    }
                    if (up != null) {
                        up.consume()
                        haptics.performHapticFeedback(HapticFeedbackType.TextHandleMove)
                        latestOnTap(up.uptimeMillis)
                    }
                }
            },
    ) {
        Row(verticalAlignment = Alignment.CenterVertically, horizontalArrangement = Arrangement.Center) {
            Text(label, color = fg, fontSize = 15.sp, fontWeight = FontWeight.SemiBold, maxLines = 1)
            if (isLocked) {
                Spacer(Modifier.width(3.dp))
                Box(Modifier.size(5.dp).clip(CircleShape).background(MaterialTheme.colorScheme.primary))
            }
        }
    }
}

@Composable
private fun RepeatableBackspaceKey(
    contentDesc: String,
    onBackspace: () -> Unit,
    modifier: Modifier = Modifier,
) {
    val haptics = LocalHapticFeedback.current
    val scope = rememberCoroutineScope()
    val latestOnBackspace by rememberUpdatedState(onBackspace)
    var pressed by remember { mutableStateOf(false) }
    val bg = if (pressed) MaterialTheme.colorScheme.errorContainer else MaterialTheme.colorScheme.surfaceContainerHigh
    val fg = if (pressed) MaterialTheme.colorScheme.onErrorContainer else MaterialTheme.colorScheme.onSurface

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
                    latestOnBackspace()
                    true
                }
            }
            .pointerInput(Unit) {
                awaitEachGesture {
                    val down = awaitFirstDown(requireUnconsumed = false)
                    down.consume()
                    pressed = true
                    haptics.performHapticFeedback(HapticFeedbackType.TextHandleMove)
                    latestOnBackspace()
                    val repeatJob = scope.launch {
                        delay(BS_INITIAL_DELAY_MS)
                        var count = 0
                        while (isActive) {
                            haptics.performHapticFeedback(HapticFeedbackType.TextHandleMove)
                            latestOnBackspace()
                            count++
                            delay(if (count >= BS_ACCEL_THRESHOLD) BS_FAST_REPEAT_MS else BS_SLOW_REPEAT_MS)
                        }
                    }
                    try {
                        waitForUpOrCancellation()?.consume()
                    } finally {
                        repeatJob.cancel()
                        pressed = false
                    }
                }
            },
    ) {
        Text("⌫", color = fg, fontSize = 18.sp, fontWeight = FontWeight.SemiBold)
    }
}

@Composable
private fun ContextualEnterKey(
    hasEmptySlot: Boolean,
    shakeTick: Int,
    strings: UiStrings,
    onClick: () -> Unit,
    modifier: Modifier = Modifier,
) {
    val shakeOffset = remember { Animatable(0f) }
    LaunchedEffect(shakeTick) {
        if (shakeTick <= 0) return@LaunchedEffect
        for (target in floatArrayOf(-10f, 10f, -6f, 6f, 0f)) {
            shakeOffset.animateTo(target, tween(durationMillis = 38))
        }
    }

    val bg = if (hasEmptySlot) MaterialTheme.colorScheme.secondaryContainer else MaterialTheme.colorScheme.primary
    val fg = if (hasEmptySlot) MaterialTheme.colorScheme.onSecondaryContainer else MaterialTheme.colorScheme.onPrimary
    val label = if (hasEmptySlot) "→□" else "⏎"
    val desc = if (hasEmptySlot) strings.nextEmptySlotLabel else strings.solveActionLabel

    Box(
        contentAlignment = Alignment.Center,
        modifier = modifier
            .height(50.dp)
            .offset { IntOffset(shakeOffset.value.roundToInt(), 0) }
            .clip(RoundedCornerShape(12.dp))
            .background(bg)
            .clickable(role = Role.Button, onClick = onClick)
            .semantics { contentDescription = desc },
    ) {
        Text(label, color = fg, fontSize = 17.sp, fontWeight = FontWeight.Bold)
    }
}
