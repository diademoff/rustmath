package org.rustmath.ui.theme

import androidx.compose.material3.MaterialTheme
import androidx.compose.runtime.Composable
import androidx.compose.ui.Modifier
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.graphics.SolidColor
import androidx.compose.ui.unit.dp
import org.rustmath.ui.motion.FluidMotion
import org.rustmath.ui.motion.lazyAnimateFloatAsState

internal object FluidSpacing {
    val Tight = 4.dp
    val Small = 8.dp
    val Medium = 12.dp
    val Standard = 16.dp
    val Large = 20.dp
    val Section = 24.dp
    val Wide = 32.dp
    val Screen = Standard
    val Card = Standard
}

internal object FluidSize {
    val Logo = 28.dp
    val TouchTarget = 48.dp
    val IconSmall = 16.dp
    val IconMedium = 20.dp
    val Icon = 24.dp
    val Hairline = 1.dp
    val Stroke = 2.dp
    val AccentBar = 4.dp
}

internal object FluidIcon {
    val Ink = SolidColor(Color.Black)
    val Brand = SolidColor(RustMathLightColors.primary)
    val OnBrand = SolidColor(RustMathLightColors.onPrimary)
    const val StrokeWidth = 2f
}

internal object FluidElevation {
    val Flat = 0.dp
    val Pressed = 2.dp
    val Raised = 4.dp
    val Popup = 8.dp
}

internal object FluidEmphasis {
    val EdgeMask = Color.Black
    const val InactiveWash = 0.12f
    const val Hint = 0.78f
    const val Divider = 0.45f
    const val Border = 0.45f
    const val SlotFill = 0.09f
    const val SelectionFill = 0.24f
    const val SelectedBackground = 0.72f
    const val GraphBand = 0.16f
    const val GraphArc = 0.85f
    const val GraphAxis = 0.72f
    const val GraphGuide = 0.55f
    const val GraphDirectrix = 0.8f
    const val Ghost = 0.34f
    const val Outline = 0.75f

    fun hintOn(background: Color, ink: Color): Color =
        ensureForeground(background, ink.copy(alpha = Hint))
}

/** Same treatment for all non-current steps, including sections inside a proof. */
@Composable
internal fun Modifier.guidedEmphasis(dimmed: Boolean): Modifier {
    val wash = lazyAnimateFloatAsState(if (dimmed) FluidEmphasis.InactiveWash else 0f, FluidMotion.NavFade)
    return washOverlay(MaterialTheme.colorScheme.background) { wash.value }
}
