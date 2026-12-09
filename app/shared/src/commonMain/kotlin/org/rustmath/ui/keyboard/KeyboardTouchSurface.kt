package org.rustmath.ui.keyboard

import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.Row
import androidx.compose.foundation.layout.Spacer
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.height
import androidx.compose.runtime.Composable
import androidx.compose.runtime.CompositionLocalProvider
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.remember
import androidx.compose.runtime.rememberCoroutineScope
import androidx.compose.runtime.rememberUpdatedState
import androidx.compose.runtime.setValue
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.geometry.Offset
import androidx.compose.ui.geometry.Rect
import androidx.compose.ui.hapticfeedback.HapticFeedbackType
import androidx.compose.ui.input.pointer.PointerId
import androidx.compose.ui.input.pointer.PointerInputScope
import androidx.compose.ui.input.pointer.pointerInput
import androidx.compose.ui.layout.LayoutCoordinates
import androidx.compose.ui.layout.onGloballyPositioned
import androidx.compose.ui.layout.onPlaced
import androidx.compose.ui.layout.positionInRoot
import androidx.compose.ui.platform.LocalDensity
import androidx.compose.ui.platform.LocalHapticFeedback
import androidx.compose.ui.platform.LocalLayoutDirection
import androidx.compose.ui.unit.LayoutDirection
import androidx.compose.ui.unit.dp
import androidx.compose.ui.unit.toSize
import kotlinx.coroutines.CoroutineScope
import kotlinx.coroutines.Job
import kotlinx.coroutines.delay
import kotlinx.coroutines.launch
import org.rustmath.editor.headless.KeyRowSpec
import org.rustmath.editor.headless.KeySpec
import org.rustmath.editor.headless.KeyVariant
import kotlin.math.abs

private const val POPUP_HOLD_DELAY_MS = 280L
private val GRID_SPACING = 5.dp

private class GridTouchConfig(
    val flickUpPx: Float,
    val flickCancelPx: Float,
    val popupSlopPx: Float,
    val popupItemWidthPx: Float,
    val popupPaddingPx: Float,
)

private class SurfaceCoordsRef {
    var coords: LayoutCoordinates? = null
    var widthPx: Float = 0f
}

private class GridSlotsRegistry(val surfaceRef: SurfaceCoordsRef) {
    val boxesBySlot = linkedMapOf<Int, KeyHitBox>()

    fun findNearest(point: Offset): Pair<Int, KeyHitBox>? {
        val list = boxesBySlot.entries.toList()
        if (list.isEmpty()) return null
        val boxes = list.map { it.value }
        val hit = KeyboardGeometry.findNearestKey(boxes, point) ?: return null
        val entry = list.firstOrNull { it.value === hit } ?: return null
        return entry.key to hit
    }
}

/**
 * Unified zero-dead-zone touch surface for the 4-row keyboard grid with Voronoi nearest-key
 * hit-testing, rolling multi-finger taps, flick-up, press-slide-release popups, and preview bubble.
 */
@Composable
internal fun KeyboardTouchSurface(
    rows: List<KeyRowSpec>,
    selectionActive: Boolean,
    shiftMode: ShiftMode,
    onCommitKey: (KeySpec, KeyVariant?, Long) -> Unit,
    modifier: Modifier = Modifier,
    onInspectKeyBounds: ((String, Rect) -> Unit)? = null,
) {
    val haptics = LocalHapticFeedback.current
    val scope = rememberCoroutineScope()
    val density = LocalDensity.current
    val cfg = remember(density) {
        with(density) {
            GridTouchConfig(
                flickUpPx = 22.dp.toPx(),
                flickCancelPx = 12.dp.toPx(),
                popupSlopPx = 14.dp.toPx(),
                popupItemWidthPx = POPUP_ITEM_WIDTH.toPx(),
                popupPaddingPx = 6.dp.toPx(),
            )
        }
    }
    val latestOnCommit by rememberUpdatedState(onCommitKey)
    // Persist surface LayoutCoordinates across constant-height sheet switches so child hit boxes always resolve.
    val surfaceRef = remember { SurfaceCoordsRef() }
    val registry = remember(rows) { GridSlotsRegistry(surfaceRef) }
    var activePress by remember(rows) { mutableStateOf<ActiveKeyPress?>(null) }

    CompositionLocalProvider(LocalLayoutDirection provides LayoutDirection.Ltr) {
        Box(
            modifier = modifier
                .fillMaxWidth()
                .onPlaced { coords ->
                    surfaceRef.coords = coords
                    surfaceRef.widthPx = coords.size.width.toFloat()
                }
                .onGloballyPositioned { coords ->
                    surfaceRef.coords = coords
                    surfaceRef.widthPx = coords.size.width.toFloat()
                }
                .pointerInput(rows, cfg) {
                    handleGridTouchLoop(
                        scope = scope,
                        registry = registry,
                        cfg = cfg,
                        getActive = { activePress },
                        setActive = { activePress = it },
                        onHaptic = { haptics.performHapticFeedback(it) },
                        onCommit = { spec, variant, now -> latestOnCommit(spec, variant, now) },
                    )
                },
        ) {
            Column(verticalArrangement = Arrangement.spacedBy(GRID_SPACING), modifier = Modifier.fillMaxWidth()) {
                var slotCounter = 0
                rows.forEach { rowSpec ->
                    KeyGridRow(rowSpec, slotCounter, registry, activePress, selectionActive, shiftMode, onInspectKeyBounds) { spec ->
                        latestOnCommit(spec, null, 0L)
                    }
                    slotCounter += rowSpec.keys.size
                }
            }

            activePress?.let { press ->
                if (press.popupOpen && press.hitBox.spec.longPressVariants().isNotEmpty()) {
                    VariantSlidePopup(press = press)
                } else {
                    KeyPreviewBubble(press = press, surfaceWidthPx = surfaceRef.widthPx)
                }
            }
        }
    }
}

@Composable
private fun KeyGridRow(
    rowSpec: KeyRowSpec,
    startSlotId: Int,
    registry: GridSlotsRegistry,
    activePress: ActiveKeyPress?,
    selectionActive: Boolean,
    shiftMode: ShiftMode,
    onInspectKeyBounds: ((String, Rect) -> Unit)?,
    onAccessibilityCommit: (KeySpec) -> Unit,
) {
    Row(
        horizontalArrangement = Arrangement.spacedBy(GRID_SPACING),
        verticalAlignment = Alignment.CenterVertically,
        modifier = Modifier.fillMaxWidth().height(KEY_HEIGHT),
    ) {
        if (rowSpec.horizontalPadWeight > 0f) Spacer(Modifier.weight(rowSpec.horizontalPadWeight))
        rowSpec.keys.forEachIndexed { idx, spec ->
            val slotId = startSlotId + idx
            val isPressed = activePress?.slotId == slotId
            KeyCapCell(
                spec = spec,
                isPressed = isPressed,
                isFlickActive = isPressed && activePress?.flickActive == true,
                selectionActive = selectionActive,
                shiftMode = shiftMode,
                onAccessibilityClick = { onAccessibilityCommit(spec) },
                modifier = Modifier
                    .weight(spec.weight)
                    .onGloballyPositioned { coords ->
                        val root = registry.surfaceRef.coords ?: return@onGloballyPositioned
                        if (root.isAttached && coords.isAttached) {
                            registry.boxesBySlot[slotId] = KeyHitBox(spec, root.localBoundingBoxOf(coords, clipBounds = false))
                            onInspectKeyBounds?.invoke(spec.keyId.name, Rect(coords.positionInRoot(), coords.size.toSize()))
                        }
                    },
            )
        }
        if (rowSpec.horizontalPadWeight > 0f) Spacer(Modifier.weight(rowSpec.horizontalPadWeight))
    }
}

private suspend fun PointerInputScope.handleGridTouchLoop(
    scope: CoroutineScope,
    registry: GridSlotsRegistry,
    cfg: GridTouchConfig,
    getActive: () -> ActiveKeyPress?,
    setActive: (ActiveKeyPress?) -> Unit,
    onHaptic: (HapticFeedbackType) -> Unit,
    onCommit: (KeySpec, KeyVariant?, Long) -> Unit,
) {
    var holdJob: Job? = null
    awaitPointerEventScope {
        while (true) {
            val event = awaitPointerEvent()
            for (change in event.changes) {
                val cur = getActive()
                if (change.pressed && !change.previousPressed) {
                    change.consume()
                    // Rolling tap: second finger touching down commits the first finger immediately.
                    if (cur != null && cur.pointerId != change.id) {
                        holdJob?.cancel()
                        commitActivePress(cur, change.uptimeMillis, setActive, onHaptic, onCommit)
                    }
                    holdJob?.cancel()
                    val found = registry.findNearest(change.position)
                    if (found != null) {
                        val (slotId, hit) = found
                        setActive(ActiveKeyPress(change.id, slotId, hit, change.position))
                        holdJob = scheduleVariantPopup(scope, change.id, hit, change.position, registry.surfaceRef, cfg, getActive, setActive, onHaptic)
                    }
                } else if (cur != null && change.id == cur.pointerId) {
                    change.consume()
                    if (!change.pressed) {
                        holdJob?.cancel()
                        commitActivePress(cur, change.uptimeMillis, setActive, onHaptic, onCommit)
                    } else {
                        updateActiveDrag(cur, change.position, cfg, holdJob, setActive)
                    }
                }
            }
        }
    }
}

private fun commitActivePress(
    press: ActiveKeyPress,
    nowMs: Long,
    setActive: (ActiveKeyPress?) -> Unit,
    onHaptic: (HapticFeedbackType) -> Unit,
    onCommit: (KeySpec, KeyVariant?, Long) -> Unit,
) {
    setActive(null)
    val chosen = when {
        press.popupOpen -> press.hitBox.spec.longPressVariants().getOrNull(press.popupSelectedIndex)
        press.flickActive -> press.hitBox.spec.flickUp
        else -> null
    }
    onHaptic(HapticFeedbackType.TextHandleMove)
    onCommit(press.hitBox.spec, chosen, nowMs)
}

private fun scheduleVariantPopup(
    scope: CoroutineScope,
    pointerId: PointerId,
    hit: KeyHitBox,
    downPos: Offset,
    surfaceRef: SurfaceCoordsRef,
    cfg: GridTouchConfig,
    getActive: () -> ActiveKeyPress?,
    setActive: (ActiveKeyPress?) -> Unit,
    onHaptic: (HapticFeedbackType) -> Unit,
): Job? {
    val popupVariants = hit.spec.longPressVariants()
    if (popupVariants.isEmpty()) return null
    return scope.launch {
        delay(POPUP_HOLD_DELAY_MS)
        val cur = getActive() ?: return@launch
        if (cur.pointerId == pointerId && !cur.flickActive) {
            val popupWidth = popupVariants.size * cfg.popupItemWidthPx + cfg.popupPaddingPx * 2f
            val popupLeft = KeyboardGeometry.computePopupLeftPx(hit.rect.center.x, popupWidth, surfaceRef.widthPx, 4f)
            val idx = KeyboardGeometry.selectPopupVariantIndex(
                fingerX = downPos.x,
                popupLeftPx = popupLeft + cfg.popupPaddingPx,
                itemWidthPx = cfg.popupItemWidthPx,
                count = popupVariants.size,
            )
            onHaptic(HapticFeedbackType.LongPress)
            setActive(cur.copy(popupOpen = true, popupLeftPx = popupLeft, popupSelectedIndex = idx))
        }
    }
}

private fun updateActiveDrag(
    cur: ActiveKeyPress,
    pos: Offset,
    cfg: GridTouchConfig,
    holdJob: Job?,
    setActive: (ActiveKeyPress?) -> Unit,
) {
    if (cur.popupOpen) {
        val nextIdx = KeyboardGeometry.selectPopupVariantIndex(
            fingerX = pos.x,
            popupLeftPx = cur.popupLeftPx + cfg.popupPaddingPx,
            itemWidthPx = cfg.popupItemWidthPx,
            count = cur.hitBox.spec.longPressVariants().size,
        )
        if (nextIdx != cur.popupSelectedIndex) setActive(cur.copy(popupSelectedIndex = nextIdx))
        return
    }
    val dy = pos.y - cur.downPos.y
    val dx = pos.x - cur.downPos.x
    if (abs(dx) > cfg.popupSlopPx || abs(dy) > cfg.popupSlopPx) holdJob?.cancel()
    if (cur.hitBox.spec.flickUp != null) {
        if (!cur.flickActive && dy <= -cfg.flickUpPx) {
            setActive(cur.copy(flickActive = true))
        } else if (cur.flickActive && dy > -cfg.flickCancelPx) {
            setActive(cur.copy(flickActive = false))
        }
    }
}
