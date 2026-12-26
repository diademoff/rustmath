package org.rustmath.ui.keyboard

import androidx.compose.foundation.Canvas
import androidx.compose.foundation.background
import androidx.compose.foundation.border
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.Row
import androidx.compose.foundation.layout.height
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.size
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Surface
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.draw.clip
import androidx.compose.ui.geometry.CornerRadius
import androidx.compose.ui.geometry.Offset
import androidx.compose.ui.geometry.Size
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.graphics.StrokeCap
import androidx.compose.ui.graphics.drawscope.Stroke
import androidx.compose.ui.input.pointer.PointerId
import androidx.compose.ui.platform.LocalDensity
import androidx.compose.ui.semantics.Role
import androidx.compose.ui.semantics.contentDescription
import androidx.compose.ui.semantics.onClick
import androidx.compose.ui.semantics.role
import androidx.compose.ui.semantics.semantics
import androidx.compose.ui.text.font.FontWeight
import androidx.compose.ui.unit.Dp
import androidx.compose.ui.unit.IntOffset
import androidx.compose.ui.unit.TextUnit
import androidx.compose.ui.unit.dp
import androidx.compose.ui.unit.sp
import androidx.compose.ui.window.Popup
import androidx.compose.ui.window.PopupProperties
import kotlin.math.roundToInt
import org.rustmath.editor.headless.KeyId
import org.rustmath.editor.headless.KeySpec
import org.rustmath.editor.headless.KeyStyle
import org.rustmath.ui.theme.FluidElevation
import org.rustmath.ui.theme.FluidEmphasis
import org.rustmath.ui.theme.FluidShapes
import org.rustmath.ui.theme.LocalSemanticColors
import org.rustmath.ui.theme.ensureForeground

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
        spec.style == KeyStyle.DIGIT -> LocalSemanticColors.current.raisedSurface
        spec.style == KeyStyle.OPERATOR -> MaterialTheme.colorScheme.surfaceContainerHigh
        else -> MaterialTheme.colorScheme.surfaceContainerLow
    }
    val fg = when {
        isPressed -> MaterialTheme.colorScheme.onSecondaryContainer
        isShiftOn || highlightWrapper -> MaterialTheme.colorScheme.onPrimaryContainer
        else -> MaterialTheme.colorScheme.onSurface
    }
    val hint = FluidEmphasis.hintOn(bg, fg)
    val fontSize = when {
        spec.label.length >= 5 -> 12.sp
        spec.label.length >= 4 -> 13.sp
        spec.label.length == 3 -> 15.sp
        else -> 18.sp
    }

    Box(
        modifier = modifier
            .height(KEY_HEIGHT)
            .clip(FluidShapes.Key)
            .background(bg)
            .then(
                if (isShiftLocked) Modifier.border(1.5.dp, MaterialTheme.colorScheme.primary, FluidShapes.Key)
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
        KeyGlyphContent(
            keyId = spec.keyId,
            label = spec.label,
            color = if (isFlickActive) hint else fg,
            fontSize = fontSize,
            fontWeight = if (spec.style == KeyStyle.DIGIT) FontWeight.SemiBold else FontWeight.Medium,
            iconHeight = 24.dp,
            modifier = Modifier.align(Alignment.Center),
        )
        spec.flickUp?.let { flick ->
            KeyGlyphContent(
                keyId = flick.keyId,
                label = flick.label,
                color = if (isFlickActive) ensureForeground(bg, MaterialTheme.colorScheme.primary) else hint,
                fontSize = MaterialTheme.typography.labelSmall.fontSize,
                fontWeight = if (isFlickActive) FontWeight.Bold else FontWeight.Medium,
                iconHeight = 12.dp,
                modifier = Modifier.align(Alignment.TopEnd).padding(top = 1.dp, end = 3.dp),
            )
        }
        if (spec.variants.isNotEmpty()) {
            Text(
                text = "⋯",
                color = hint,
                fontSize = MaterialTheme.typography.labelSmall.fontSize,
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
    val activeFlick = press.hitBox.spec.flickUp?.takeIf { press.flickActive }
    val activeKeyId = activeFlick?.keyId ?: press.hitBox.spec.keyId
    val text = activeFlick?.label ?: press.hitBox.spec.label

    Popup(
        alignment = Alignment.TopStart,
        offset = IntOffset(leftPx.roundToInt(), topPx.roundToInt()),
        properties = PopupProperties(focusable = false),
    ) {
        Surface(
            shape = FluidShapes.Popup,
            color = MaterialTheme.colorScheme.inverseSurface,
            shadowElevation = FluidElevation.Popup,
            modifier = Modifier.size(BUBBLE_SIZE),
        ) {
            Box(contentAlignment = Alignment.Center) {
                KeyGlyphContent(
                    keyId = activeKeyId,
                    label = text,
                    color = MaterialTheme.colorScheme.inverseOnSurface,
                    fontSize = if (text.length >= 4) 14.sp else 20.sp,
                    fontWeight = FontWeight.Bold,
                    iconHeight = 26.dp,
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
            shape = FluidShapes.Popup,
            color = MaterialTheme.colorScheme.surfaceContainerHighest,
            tonalElevation = FluidElevation.Flat,
            shadowElevation = FluidElevation.Popup,
        ) {
            Row(modifier = Modifier.padding(6.dp)) {
                press.hitBox.spec.longPressVariants().forEachIndexed { idx, variant ->
                    val selected = idx == press.popupSelectedIndex
                    Box(
                        contentAlignment = Alignment.Center,
                        modifier = Modifier
                            .size(width = POPUP_ITEM_WIDTH, height = POPUP_ITEM_HEIGHT)
                            .clip(FluidShapes.KeyInner)
                            .background(
                                if (selected) MaterialTheme.colorScheme.primary
                                else LocalSemanticColors.current.raisedSurface,
                            ),
                    ) {
                        KeyGlyphContent(
                            keyId = variant.keyId,
                            label = variant.label,
                            color = if (selected) MaterialTheme.colorScheme.onPrimary else MaterialTheme.colorScheme.onSurface,
                            fontSize = if (variant.label.length >= 4) 13.sp else 16.sp,
                            fontWeight = FontWeight.SemiBold,
                            iconHeight = 22.dp,
                        )
                    }
                }
            }
        }
    }
}

@Composable
private fun KeyGlyphContent(
    keyId: KeyId,
    label: String,
    color: Color,
    fontSize: TextUnit,
    fontWeight: FontWeight,
    iconHeight: Dp,
    modifier: Modifier = Modifier,
) {
    when (keyId) {
        KeyId.FRACTION -> FractionKeyIcon(mixed = false, color = color, heightDp = iconHeight, modifier = modifier)
        KeyId.MIXED_FRACTION -> FractionKeyIcon(mixed = true, color = color, heightDp = iconHeight, modifier = modifier)
        else -> Text(
            text = label,
            color = color,
            fontSize = fontSize,
            fontWeight = fontWeight,
            maxLines = 1,
            modifier = modifier,
        )
    }
}

/**
 * Vector key-cap glyph for simple (`□` over `□`) and mixed (`□` beside `□` over `□`) fractions
 * so the numerator always sits vertically above the denominator across caps, popups, and hints.
 */
@Composable
private fun FractionKeyIcon(
    mixed: Boolean,
    color: Color,
    heightDp: Dp,
    modifier: Modifier = Modifier,
) {
    val widthDp = if (mixed) heightDp * 1.24f else heightDp * 0.80f
    Canvas(modifier = modifier.size(width = widthDp, height = heightDp)) {
        val h = size.height
        val cy = h * 0.5f
        val boxStroke = (h * 0.065f).coerceIn(0.85.dp.toPx(), 1.6.dp.toPx())
        val barStroke = (h * 0.075f).coerceIn(1.0.dp.toPx(), 1.8.dp.toPx())
        val corner = CornerRadius(h * 0.075f, h * 0.075f)
        val fill = color.copy(alpha = FluidEmphasis.SlotFill)

        fun drawSlotBox(left: Float, top: Float, width: Float, height: Float) {
            drawRoundRect(fill, Offset(left, top), Size(width, height), corner)
            drawRoundRect(color, Offset(left, top), Size(width, height), corner, style = Stroke(boxStroke))
        }

        val barW: Float
        val boxW: Float
        val boxH: Float
        val fracCx: Float
        if (mixed) {
            val wholeW = h * 0.36f
            val wholeH = h * 0.48f
            val wholeLeft = h * 0.05f
            drawSlotBox(wholeLeft, cy - wholeH * 0.5f, wholeW, wholeH)
            barW = h * 0.60f
            boxW = h * 0.38f
            boxH = h * 0.32f
            fracCx = wholeLeft + wholeW + h * 0.11f + barW * 0.5f
        } else {
            barW = h * 0.68f
            boxW = h * 0.42f
            boxH = h * 0.34f
            fracCx = size.width * 0.5f
        }

        val gap = h * 0.095f
        drawSlotBox(fracCx - boxW * 0.5f, cy - gap - boxH, boxW, boxH)
        drawLine(
            color = color,
            start = Offset(fracCx - barW * 0.5f, cy),
            end = Offset(fracCx + barW * 0.5f, cy),
            strokeWidth = barStroke,
            cap = StrokeCap.Round,
        )
        drawSlotBox(fracCx - boxW * 0.5f, cy + gap, boxW, boxH)
    }
}
