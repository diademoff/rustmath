package org.rustmath.ui.keyboard

import androidx.compose.foundation.background
import androidx.compose.foundation.border
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.Row
import androidx.compose.foundation.layout.height
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.size
import androidx.compose.foundation.shape.RoundedCornerShape
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Surface
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.draw.clip
import androidx.compose.ui.geometry.Offset
import androidx.compose.ui.input.pointer.PointerId
import androidx.compose.ui.platform.LocalDensity
import androidx.compose.ui.semantics.Role
import androidx.compose.ui.semantics.contentDescription
import androidx.compose.ui.semantics.onClick
import androidx.compose.ui.semantics.role
import androidx.compose.ui.semantics.semantics
import androidx.compose.ui.text.font.FontWeight
import androidx.compose.ui.unit.IntOffset
import androidx.compose.ui.unit.dp
import androidx.compose.ui.unit.sp
import androidx.compose.ui.window.Popup
import androidx.compose.ui.window.PopupProperties
import org.rustmath.editor.headless.KeyId
import org.rustmath.editor.headless.KeySpec
import org.rustmath.editor.headless.KeyStyle
import kotlin.math.roundToInt

internal val KEY_HEIGHT = 48.dp
internal val POPUP_ITEM_WIDTH = 48.dp
private val POPUP_ITEM_HEIGHT = 44.dp
private val POPUP_GAP = 8.dp
private val BUBBLE_SIZE = 52.dp

private val WRAPPER_KEY_IDS = setOf(
    KeyId.FRACTION, KeyId.SQRT, KeyId.CUBE_ROOT, KeyId.NTH_ROOT,
    KeyId.SQUARE, KeyId.POWER, KeyId.CUBE, KeyId.RECIPROCAL,
    KeyId.LPAREN, KeyId.ABS, KeyId.LN, KeyId.EXP_E, KeyId.LOG10, KeyId.LOG2, KeyId.LOG_BASE,
    KeyId.SIN, KeyId.COS, KeyId.TAN, KeyId.COT, KeyId.SEC, KeyId.CSC,
    KeyId.ASIN, KeyId.ACOS, KeyId.ATAN, KeyId.ACOT,
    KeyId.SINH, KeyId.COSH, KeyId.TANH,
    KeyId.REAL_PART, KeyId.IMAG_PART, KeyId.CONJUGATE, KeyId.DET,
)

internal data class ActiveKeyPress(
    val pointerId: PointerId,
    val slotId: Int,
    val hitBox: KeyHitBox,
    val downPos: Offset,
    val flickActive: Boolean = false,
    val popupOpen: Boolean = false,
    val popupLeftPx: Float = 0f,
    val popupSelectedIndex: Int = 0,
)

@Composable
internal fun KeyCapCell(
    spec: KeySpec,
    isPressed: Boolean,
    isFlickActive: Boolean,
    selectionActive: Boolean,
    shiftMode: ShiftMode,
    onAccessibilityClick: () -> Unit,
    modifier: Modifier = Modifier,
) {
    val isShiftLocked = spec.keyId == KeyId.SHIFT && shiftMode == ShiftMode.LOCKED
    val isShiftOn = spec.keyId == KeyId.SHIFT && shiftMode != ShiftMode.OFF
    val highlightWrapper = selectionActive && spec.keyId in WRAPPER_KEY_IDS

    val bg = when {
        isPressed -> MaterialTheme.colorScheme.secondaryContainer
        isShiftOn || highlightWrapper -> MaterialTheme.colorScheme.primaryContainer
        spec.style == KeyStyle.DIGIT -> MaterialTheme.colorScheme.surfaceContainerLowest
        spec.style == KeyStyle.OPERATOR -> MaterialTheme.colorScheme.surfaceContainerHighest
        else -> MaterialTheme.colorScheme.surfaceContainerHigh
    }
    val fg = if (isShiftOn || highlightWrapper) MaterialTheme.colorScheme.onPrimaryContainer else MaterialTheme.colorScheme.onSurface
    val fontSize = when {
        spec.label.length >= 5 -> 12.sp
        spec.label.length >= 4 -> 13.sp
        spec.label.length == 3 -> 15.sp
        else -> 18.sp
    }

    Box(
        modifier = modifier
            .height(KEY_HEIGHT)
            .clip(RoundedCornerShape(11.dp))
            .background(bg)
            .then(
                if (isShiftLocked) Modifier.border(1.5.dp, MaterialTheme.colorScheme.primary, RoundedCornerShape(11.dp))
                else Modifier,
            )
            .semantics {
                contentDescription = spec.contentDescription
                role = Role.Button
                onClick {
                    onAccessibilityClick()
                    true
                }
            },
    ) {
        Text(
            text = spec.label,
            color = fg.copy(alpha = if (isFlickActive) 0.4f else 1f),
            fontSize = fontSize,
            fontWeight = if (spec.style == KeyStyle.DIGIT) FontWeight.SemiBold else FontWeight.Medium,
            maxLines = 1,
            modifier = Modifier.align(Alignment.Center),
        )
        spec.flickUp?.let { flick ->
            Text(
                text = flick.label,
                color = if (isFlickActive) MaterialTheme.colorScheme.primary else fg.copy(alpha = 0.52f),
                fontSize = 10.sp,
                fontWeight = if (isFlickActive) FontWeight.Bold else FontWeight.Medium,
                maxLines = 1,
                modifier = Modifier.align(Alignment.TopEnd).padding(top = 2.dp, end = 4.dp),
            )
        }
        if (spec.variants.isNotEmpty()) {
            Text(
                text = "⋯",
                color = fg.copy(alpha = 0.45f),
                fontSize = 10.sp,
                modifier = Modifier.align(Alignment.BottomEnd).padding(end = 4.dp),
            )
        }
    }
}

@Composable
internal fun KeyPreviewBubble(
    press: ActiveKeyPress,
    surfaceWidthPx: Float,
) {
    val density = LocalDensity.current
    val bubblePx = with(density) { BUBBLE_SIZE.toPx() }
    val gapPx = with(density) { POPUP_GAP.toPx() }
    val marginPx = with(density) { 4.dp.toPx() }
    val leftPx = KeyboardGeometry.computePopupLeftPx(press.hitBox.rect.center.x, bubblePx, surfaceWidthPx, marginPx)
    val topPx = press.hitBox.rect.top - bubblePx - gapPx
    val text = if (press.flickActive && press.hitBox.spec.flickUp != null) press.hitBox.spec.flickUp.label else press.hitBox.spec.label

    Popup(
        alignment = Alignment.TopStart,
        offset = IntOffset(leftPx.roundToInt(), topPx.roundToInt()),
        properties = PopupProperties(focusable = false),
    ) {
        Surface(
            shape = RoundedCornerShape(14.dp),
            color = MaterialTheme.colorScheme.inverseSurface,
            shadowElevation = 6.dp,
            modifier = Modifier.size(BUBBLE_SIZE),
        ) {
            Box(contentAlignment = Alignment.Center) {
                Text(
                    text = text,
                    color = MaterialTheme.colorScheme.inverseOnSurface,
                    fontSize = if (text.length >= 4) 14.sp else 20.sp,
                    fontWeight = FontWeight.Bold,
                    maxLines = 1,
                )
            }
        }
    }
}

@Composable
internal fun VariantSlidePopup(press: ActiveKeyPress) {
    val density = LocalDensity.current
    val itemHeightPx = with(density) { POPUP_ITEM_HEIGHT.toPx() }
    val padPx = with(density) { 6.dp.toPx() }
    val gapPx = with(density) { POPUP_GAP.toPx() }
    val topPx = press.hitBox.rect.top - (itemHeightPx + padPx * 2f) - gapPx

    Popup(
        alignment = Alignment.TopStart,
        offset = IntOffset(press.popupLeftPx.roundToInt(), topPx.roundToInt()),
        properties = PopupProperties(focusable = false),
    ) {
        Surface(
            shape = RoundedCornerShape(14.dp),
            color = MaterialTheme.colorScheme.surfaceContainerHighest,
            tonalElevation = 8.dp,
            shadowElevation = 8.dp,
        ) {
            Row(modifier = Modifier.padding(6.dp)) {
                press.hitBox.spec.variants.forEachIndexed { idx, variant ->
                    val selected = idx == press.popupSelectedIndex
                    Box(
                        contentAlignment = Alignment.Center,
                        modifier = Modifier
                            .size(width = POPUP_ITEM_WIDTH, height = POPUP_ITEM_HEIGHT)
                            .clip(RoundedCornerShape(10.dp))
                            .background(
                                if (selected) MaterialTheme.colorScheme.primary
                                else MaterialTheme.colorScheme.surfaceContainerLowest,
                            ),
                    ) {
                        Text(
                            text = variant.label,
                            color = if (selected) MaterialTheme.colorScheme.onPrimary else MaterialTheme.colorScheme.onSurface,
                            fontSize = if (variant.label.length >= 4) 13.sp else 16.sp,
                            fontWeight = FontWeight.SemiBold,
                            maxLines = 1,
                        )
                    }
                }
            }
        }
    }
}
