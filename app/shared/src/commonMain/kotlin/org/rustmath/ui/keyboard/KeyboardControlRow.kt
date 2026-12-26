package org.rustmath.ui.keyboard

import androidx.compose.animation.core.Animatable
import androidx.compose.animation.core.spring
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
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.runtime.LaunchedEffect
import androidx.compose.runtime.SideEffect
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableIntStateOf
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.remember
import androidx.compose.runtime.rememberCoroutineScope
import androidx.compose.runtime.rememberUpdatedState
import androidx.compose.runtime.setValue
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.draw.clip
import androidx.compose.ui.draw.drawWithContent
import androidx.compose.ui.geometry.CornerRadius
import androidx.compose.ui.geometry.Offset
import androidx.compose.ui.geometry.Rect
import androidx.compose.ui.geometry.Size
import androidx.compose.ui.input.pointer.pointerInput
import androidx.compose.ui.layout.onGloballyPositioned
import androidx.compose.ui.layout.positionInRoot
import androidx.compose.ui.platform.LocalDensity
import androidx.compose.ui.semantics.Role
import androidx.compose.ui.semantics.contentDescription
import androidx.compose.ui.semantics.onLongClick
import androidx.compose.ui.semantics.semantics
import androidx.compose.ui.semantics.stateDescription
import androidx.compose.ui.text.font.FontWeight
import androidx.compose.ui.unit.IntOffset
import androidx.compose.ui.unit.LayoutDirection
import androidx.compose.ui.unit.dp
import androidx.compose.ui.unit.sp
import androidx.compose.ui.unit.toSize
import kotlinx.coroutines.delay
import kotlinx.coroutines.isActive
import kotlinx.coroutines.launch
import org.rustmath.editor.engine.EditorCommand
import org.rustmath.editor.headless.KeyboardTab
import org.rustmath.editor.model.InputValidation
import org.rustmath.ui.i18n.EditorText
import org.rustmath.ui.i18n.UiStrings
import org.rustmath.ui.math.LocalFormulaLocale
import org.rustmath.ui.motion.FluidMotion
import org.rustmath.ui.motion.LocalMotionScale
import org.rustmath.ui.motion.PRESS_SCALE_ROW
import org.rustmath.ui.motion.lazyAnimateFloatAsState
import org.rustmath.ui.motion.pressBounce
import org.rustmath.ui.motion.rememberElasticPill
import org.rustmath.ui.motion.rememberFluidHaptics
import org.rustmath.ui.theme.FluidShapes
import org.rustmath.ui.theme.withPresence
import kotlin.math.roundToInt

private const val BS_INITIAL_DELAY_MS = 360L
private const val BS_SLOW_REPEAT_MS = 95L
private const val BS_FAST_REPEAT_MS = 45L
private const val BS_ACCEL_THRESHOLD = 6

/** Non-snapshot holder so tracking the previous tab never schedules a second recomposition. */
private class TabSlotTracker(var prevTab: KeyboardTab, var lastSlot: Int)

/**
 * Fixed-weight bottom control row (`1 / 1 / 2 / 1 / 1`, height `50.dp`) shared across all 3 sheets.
 * All five keys remain direct siblings with identical `5.dp` gaps so key widths align with the
 * 6-column keyboard grid. A foreground dual-spring elastic accent pill glides between `FUNCTIONS`
 * and `ABC` in the draw phase (honoring RTL) without being occluded by key backgrounds.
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
        modifier = modifier.fillMaxWidth().height(50.dp).sheetIndicator(sheetState.activeTab),
    ) {
        PositionalSheetKey(
            KeyboardTab.FUNCTIONS, strings.tabFunctions,
            activeReturnLabel = strings.tabMain,
            sheetState = sheetState,
            onTap = { now -> onSheetKeyTap(KeyboardTab.FUNCTIONS, now) },
            onLongPress = { onSheetKeyLongPress(KeyboardTab.FUNCTIONS) },
            modifier = Modifier.weight(1f).reportKey("SHEET_FUNCTIONS"),
        )
        PositionalSheetKey(
            KeyboardTab.ABC, strings.tabAbc,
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
private fun Modifier.sheetIndicator(tab: KeyboardTab): Modifier {
    val tracker = remember { TabSlotTracker(tab, if (tab == KeyboardTab.ABC) 1 else 0) }
    val activeSlot = when (tab) {
        KeyboardTab.FUNCTIONS -> 0
        KeyboardTab.ABC -> 1
        KeyboardTab.MAIN -> tracker.lastSlot
    }
    val animateBetweenSheets = tracker.prevTab != KeyboardTab.MAIN && tab != KeyboardTab.MAIN
    SideEffect {
        tracker.prevTab = tab
        tracker.lastSlot = activeSlot
    }

    val sheetPill = rememberElasticPill(activeSlot, animate = animateBetweenSheets)
    val sheetPillPresence = lazyAnimateFloatAsState(
        targetValue = if (tab == KeyboardTab.MAIN) 0f else 1f,
        token = FluidMotion.Snappy,
    )
    val pillAccent = MaterialTheme.colorScheme.primary
    return drawWithContent {
        drawContent()
        val presence = sheetPillPresence.value
        if (presence <= 0.001f) return@drawWithContent
        val gapPx = 5.dp.toPx()
        val slotWidth = (size.width - 4f * gapPx) / 6f
        if (slotWidth <= 0f) return@drawWithContent
        val stride = slotWidth + gapPx
        val insetPx = 10.dp.toPx().coerceAtMost(slotWidth * 0.25f)
        val barHeightPx = 3.dp.toPx()
        val ltrLeft = (sheetPill.start * stride + insetPx).coerceIn(0f, size.width)
        val ltrRight = (sheetPill.end * stride + slotWidth - insetPx).coerceIn(ltrLeft, size.width)
        val isRtl = layoutDirection == LayoutDirection.Rtl
        val left = if (isRtl) size.width - ltrRight else ltrLeft
        val right = if (isRtl) size.width - ltrLeft else ltrRight
        val barWidth = (right - left).coerceAtLeast(barHeightPx)
        val radiusPx = barHeightPx / 2f
        drawRoundRect(
            color = pillAccent.withPresence(presence),
            topLeft = Offset(left, size.height - barHeightPx - 3.dp.toPx()),
            size = Size(barWidth, barHeightPx),
            cornerRadius = CornerRadius(radiusPx, radiusPx),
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
    val haptics = rememberFluidHaptics()
    val isActive = sheetState.activeTab == ownedSheet
    val isLocked = isActive && sheetState.sheetLocked
    val locale = LocalFormulaLocale.current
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
            .pressBounce(pressedScale = PRESS_SCALE_ROW)
            .clip(FluidShapes.CardCompact)
            .background(bg)
            .then(if (isLocked) Modifier.border(1.5.dp, MaterialTheme.colorScheme.primary, FluidShapes.CardCompact) else Modifier)
            .keyboardButton { haptics.tick(); latestOnTap(KeyboardGeometry.SEMANTIC_TAP) }
            .semantics {
                contentDescription = label
                if (isLocked) stateDescription = EditorText.KEYBOARD_PINNED[locale]
                onLongClick(label = EditorText.PIN_KEYBOARD[locale]) {
                    haptics.longPress()
                    latestOnLongPress()
                    true
                }
            }
            .sheetGestures(
                ownedSheet,
                onTap = { haptics.tick(); latestOnTap(it) },
                onLongPress = { haptics.longPress(); latestOnLongPress() },
            ),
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
    val haptics = rememberFluidHaptics()
    val scope = rememberCoroutineScope()
    val latestOnBackspace by rememberUpdatedState(onBackspace)
    var pressed by remember { mutableStateOf(false) }
    val bg = if (pressed) MaterialTheme.colorScheme.errorContainer else MaterialTheme.colorScheme.surfaceContainerHigh
    val fg = if (pressed) MaterialTheme.colorScheme.onErrorContainer else MaterialTheme.colorScheme.onSurface

    Box(
        contentAlignment = Alignment.Center,
        modifier = modifier
            .height(50.dp)
            .pressBounce(pressedScale = PRESS_SCALE_ROW)
            .clip(FluidShapes.CardCompact)
            .background(bg)
            .keyboardButton { latestOnBackspace() }
            .semantics { contentDescription = contentDesc }
            .pointerInput(Unit) {
                awaitEachGesture {
                    val down = awaitFirstDown(requireUnconsumed = false)
                    down.consume()
                    pressed = true
                    haptics.tick()
                    latestOnBackspace()
                    val repeatJob = scope.launch {
                        delay(BS_INITIAL_DELAY_MS)
                        var count = 0
                        while (isActive) {
                            haptics.tick(); latestOnBackspace(); count++
                            delay(if (count >= BS_ACCEL_THRESHOLD) BS_FAST_REPEAT_MS else BS_SLOW_REPEAT_MS)
                        }
                    }
                    try { waitForUpOrCancellation()?.consume() } finally { repeatJob.cancel(); pressed = false }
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
    val motionEnabled = LocalMotionScale.current > 0f
    val density = LocalDensity.current.density
    val haptics = rememberFluidHaptics()
    val shakeOffset = remember { Animatable(0f) }
    var lastShake by remember { mutableIntStateOf(0) }
    LaunchedEffect(shakeTick, motionEnabled) {
        shakeOffset.snapTo(0f)
        if (lastShake == shakeTick) return@LaunchedEffect
        lastShake = shakeTick
        if (!motionEnabled || shakeTick <= 0) return@LaunchedEffect
        // Density-scaled underdamped spring gives a consistent ~7dp shake peak across 1x-4x screens.
        shakeOffset.animateTo(
            targetValue = 0f,
            animationSpec = spring(dampingRatio = 0.28f, stiffness = 900f, visibilityThreshold = 0.5f * density),
            initialVelocity = -300f * density,
        )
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
            .pressBounce(pressedScale = PRESS_SCALE_ROW)
            .clip(FluidShapes.CardCompact)
            .background(bg)
            .clickable(role = Role.Button) {
                if (hasEmptySlot) haptics.tick() else haptics.confirm()
                onClick()
            }
            .semantics { contentDescription = desc },
    ) {
        Text(label, color = fg, fontSize = 17.sp, fontWeight = FontWeight.Bold)
    }
}
