package org.rustmath.ui.theme

import androidx.compose.foundation.shape.CornerBasedShape
import androidx.compose.foundation.shape.CornerSize
import androidx.compose.material3.Shapes
import androidx.compose.runtime.Immutable
import androidx.compose.ui.geometry.Size
import androidx.compose.ui.geometry.toRect
import androidx.compose.ui.graphics.Outline
import androidx.compose.ui.graphics.Path
import androidx.compose.ui.graphics.Shape
import androidx.compose.ui.unit.Dp
import androidx.compose.ui.unit.LayoutDirection
import androidx.compose.ui.unit.dp

private const val CIRCLE_KAPPA = 0.5523f

/**
 * Continuous corners with Material's logical corner contract. Sheets, menus and other
 * controls may copy the shape and zero just one edge, including in right-to-left layouts.
 */
@Immutable
class SmoothCornerShape private constructor(
    topStart: CornerSize,
    topEnd: CornerSize,
    bottomEnd: CornerSize,
    bottomStart: CornerSize,
    val smoothing: Float,
) : CornerBasedShape(topStart, topEnd, bottomEnd, bottomStart) {
    constructor(cornerRadius: Dp, smoothing: Float = 0.6f, topOnly: Boolean = false) : this(
        CornerSize(cornerRadius),
        CornerSize(cornerRadius),
        CornerSize(if (topOnly) 0.dp else cornerRadius),
        CornerSize(if (topOnly) 0.dp else cornerRadius),
        smoothing,
    )

    override fun copy(
        topStart: CornerSize,
        topEnd: CornerSize,
        bottomEnd: CornerSize,
        bottomStart: CornerSize,
    ) = SmoothCornerShape(topStart, topEnd, bottomEnd, bottomStart, smoothing)

    override fun createOutline(
        size: Size,
        topStart: Float,
        topEnd: Float,
        bottomEnd: Float,
        bottomStart: Float,
        layoutDirection: LayoutDirection,
    ): Outline {
        if (size.minDimension <= 0f || topStart + topEnd + bottomEnd + bottomStart == 0f) {
            return Outline.Rectangle(size.toRect())
        }
        val ltr = layoutDirection == LayoutDirection.Ltr
        val smooth = smoothing.coerceIn(0f, 1f)
        fun extent(start: Float, end: Float) =
            ((if (ltr) start else end) * (1f + smooth)).coerceAtMost(size.minDimension / 2f)
        val tl = extent(topStart, topEnd)
        val tr = extent(topEnd, topStart)
        val bl = extent(bottomStart, bottomEnd)
        val br = extent(bottomEnd, bottomStart)
        val k = (1f - CIRCLE_KAPPA) * (1f - 0.5f * smooth)
        val w = size.width
        val h = size.height
        return Outline.Generic(Path().apply {
            moveTo(0f, tl)
            if (tl > 0f) cubicTo(0f, tl * k, tl * k, 0f, tl, 0f)
            lineTo(w - tr, 0f)
            if (tr > 0f) cubicTo(w - tr * k, 0f, w, tr * k, w, tr)
            lineTo(w, h - br)
            if (br > 0f) cubicTo(w, h - br * k, w - br * k, h, w - br, h)
            lineTo(bl, h)
            if (bl > 0f) cubicTo(bl * k, h, 0f, h - bl * k, 0f, h - bl)
            close()
        })
    }

    override fun equals(other: Any?): Boolean =
        other is SmoothCornerShape && other.smoothing == smoothing &&
            other.topStart == topStart && other.topEnd == topEnd &&
            other.bottomStart == bottomStart && other.bottomEnd == bottomEnd

    override fun hashCode(): Int {
        var result = smoothing.hashCode()
        result = result * 31 + topStart.hashCode()
        result = result * 31 + topEnd.hashCode()
        result = result * 31 + bottomEnd.hashCode()
        return result * 31 + bottomStart.hashCode()
    }
}

object FluidShapes {
    val Subtle = SmoothCornerShape(4.dp)
    val KeyInner = SmoothCornerShape(8.dp)
    val Key = SmoothCornerShape(12.dp)
    val Chip = SmoothCornerShape(8.dp)
    val Control = SmoothCornerShape(12.dp)
    val CardCompact = SmoothCornerShape(12.dp)
    val Card = SmoothCornerShape(16.dp)
    val Panel = SmoothCornerShape(28.dp)
    val Sheet = SmoothCornerShape(28.dp, topOnly = true)
    val Popup = SmoothCornerShape(16.dp)
    val Pill = SmoothCornerShape(100.dp)

    private val cardSteps: Array<SmoothCornerShape> = Array(17) { SmoothCornerShape(it.dp) }

    /** Quantized card corners avoid allocations during continuous transitions. */
    fun cardForProgress(progress: Float): Shape =
        cardSteps[(progress.coerceIn(0f, 1f) * (cardSteps.size - 1) + 0.5f).toInt()]
}

internal val RustMathShapes = Shapes(
    extraSmall = FluidShapes.Subtle,
    small = FluidShapes.Chip,
    medium = FluidShapes.Control,
    large = FluidShapes.Card,
    extraLarge = FluidShapes.Panel,
)
