package org.rustmath.ui.keyboard

import androidx.compose.ui.geometry.Offset
import androidx.compose.ui.geometry.Rect
import org.rustmath.editor.headless.KeySpec
import org.rustmath.editor.headless.KeyboardTab

data class KeyHitBox(
    val spec: KeySpec,
    val rect: Rect,
)

enum class ShiftMode {
    OFF,
    ONE_SHOT,
    LOCKED,
}

data class KeyboardSheetState(
    val activeTab: KeyboardTab = KeyboardTab.MAIN,
    val sheetLocked: Boolean = false,
    val shiftMode: ShiftMode = ShiftMode.OFF,
    val lastSheetTapMs: Long = -1L,
    val lastSheetTapTarget: KeyboardTab? = null,
    val lastShiftTapMs: Long = -1L,
) {
    val isUppercase: Boolean get() = shiftMode != ShiftMode.OFF
}

/**
 * Pure hit-testing, popup geometry, and sheet-lock / auto-return state machine for the keyboard.
 */
object KeyboardGeometry {
    const val DOUBLE_TAP_LOCK_WINDOW_MS = 350L
    // Accessibility actions never participate in pointer double taps.
    internal const val SEMANTIC_TAP = -1L

    /**
     * Voronoi nearest-key resolver over the entire key grid so visual gaps between keys have
     * zero dead zones. Exact containment wins immediately; otherwise nearest rectangle edge wins.
     */
    fun findNearestKey(boxes: List<KeyHitBox>, point: Offset): KeyHitBox? {
        if (boxes.isEmpty()) return null
        val exact = boxes.firstOrNull { point.x in it.rect.left..it.rect.right && point.y in it.rect.top..it.rect.bottom }
        if (exact != null) return exact
        return boxes.minByOrNull { box -> distSquaredToRect(point, box.rect) }
    }

    /**
     * Computes the horizontal origin of a floating popup or preview bubble clamped cleanly
     * inside `[marginPx .. containerWidthPx - popupWidthPx - marginPx]`.
     */
    fun computePopupLeftPx(
        anchorCenterX: Float,
        popupWidthPx: Float,
        containerWidthPx: Float,
        marginPx: Float,
    ): Float {
        val raw = anchorCenterX - popupWidthPx * 0.5f
        val maxLeft = (containerWidthPx - popupWidthPx - marginPx).coerceAtLeast(marginPx)
        return raw.coerceIn(marginPx, maxLeft)
    }

    /**
     * Maps the finger's horizontal coordinate inside a press-slide-release popup to a valid variant index.
     */
    fun selectPopupVariantIndex(
        fingerX: Float,
        popupLeftPx: Float,
        itemWidthPx: Float,
        count: Int,
    ): Int {
        if (count <= 1 || itemWidthPx <= 0f) return 0
        val idx = ((fingerX - popupLeftPx) / itemWidthPx).toInt()
        return idx.coerceIn(0, count - 1)
    }

    /**
     * Handles positional sheet key taps (`ownedSheet` is [KeyboardTab.FUNCTIONS] for Pos 1 or
     * [KeyboardTab.ABC] for Pos 2):
     * - From another sheet -> switches one-shot to [ownedSheet].
     * - Second tap on the same positional key within [DOUBLE_TAP_LOCK_WINDOW_MS] -> locks [ownedSheet].
     * - Tap after the double-tap window while already on [ownedSheet] -> returns to [KeyboardTab.MAIN].
     */
    fun onSheetKeyTap(
        state: KeyboardSheetState,
        ownedSheet: KeyboardTab,
        nowMs: Long,
    ): KeyboardSheetState {
        if (state.activeTab != ownedSheet) {
            return state.copy(
                activeTab = ownedSheet,
                sheetLocked = false,
                shiftMode = if (ownedSheet == KeyboardTab.ABC) state.shiftMode else ShiftMode.OFF,
                lastSheetTapMs = nowMs,
                lastSheetTapTarget = if (nowMs == SEMANTIC_TAP) null else ownedSheet,
            )
        }
        val isQuickDoubleTap = !state.sheetLocked &&
            state.lastSheetTapTarget == ownedSheet &&
            state.lastSheetTapMs >= 0L &&
            (nowMs - state.lastSheetTapMs) in 0L..DOUBLE_TAP_LOCK_WINDOW_MS

        return if (isQuickDoubleTap) {
            state.copy(
                sheetLocked = true,
                lastSheetTapMs = -1L,
                lastSheetTapTarget = null,
            )
        } else {
            state.copy(
                activeTab = KeyboardTab.MAIN,
                sheetLocked = false,
                shiftMode = ShiftMode.OFF,
                lastSheetTapMs = -1L,
                lastSheetTapTarget = null,
            )
        }
    }

    /**
     * Long-pressing a positional sheet key immediately opens and locks that sheet.
     */
    fun onSheetKeyLongPress(
        state: KeyboardSheetState,
        ownedSheet: KeyboardTab,
    ): KeyboardSheetState = state.copy(
        activeTab = ownedSheet,
        sheetLocked = true,
        lastSheetTapMs = -1L,
        lastSheetTapTarget = null,
    )

    /**
     * Handles `⇧` taps on the `abc` sheet: Off -> One-Shot -> Double-tap Locked -> Off.
     */
    fun onShiftTap(state: KeyboardSheetState, nowMs: Long): KeyboardSheetState {
        val quickDouble = state.shiftMode == ShiftMode.ONE_SHOT &&
            state.lastShiftTapMs >= 0L &&
            (nowMs - state.lastShiftTapMs) in 0L..DOUBLE_TAP_LOCK_WINDOW_MS
        return when {
            quickDouble -> state.copy(shiftMode = ShiftMode.LOCKED, lastShiftTapMs = -1L)
            state.shiftMode == ShiftMode.OFF -> state.copy(shiftMode = ShiftMode.ONE_SHOT, lastShiftTapMs = nowMs)
            else -> state.copy(shiftMode = ShiftMode.OFF, lastShiftTapMs = -1L)
        }
    }

    /**
     * Applies auto-return to [KeyboardTab.MAIN] and one-shot shift consumption after inserting a key.
     */
    fun onContentKeyCommitted(
        state: KeyboardSheetState,
        autoReturnSheet: Boolean,
    ): KeyboardSheetState {
        val nextShift = if (state.shiftMode == ShiftMode.ONE_SHOT) ShiftMode.OFF else state.shiftMode
        val shouldReturn = autoReturnSheet && state.activeTab != KeyboardTab.MAIN && !state.sheetLocked
        return if (shouldReturn) {
            state.copy(
                activeTab = KeyboardTab.MAIN,
                sheetLocked = false,
                shiftMode = ShiftMode.OFF,
                lastSheetTapMs = -1L,
                lastSheetTapTarget = null,
            )
        } else {
            state.copy(shiftMode = nextShift)
        }
    }

    private fun distSquaredToRect(p: Offset, r: Rect): Float {
        val dx = when {
            p.x < r.left -> r.left - p.x
            p.x > r.right -> p.x - r.right
            else -> 0f
        }
        val dy = when {
            p.y < r.top -> r.top - p.y
            p.y > r.bottom -> p.y - r.bottom
            else -> 0f
        }
        return dx * dx + dy * dy
    }
}
