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
    val FloatingControls = Large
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
    val EdgeFade = 16.dp
}

/** Geometry for derivation connectors and the step navigation indicator. */
internal object StepMetrics {
    val GuideClearance = FluidSize.TouchTarget + FluidSpacing.Standard * 2 + FluidSize.EdgeFade
    val ConnectorWidth = 20.dp
    val ConnectorHeight = 36.dp
    val ConnectorGutter = ConnectorWidth + FluidSpacing.Small * 2
    val ArrowHead = 5.5.dp
    val ArrowStem = 12.dp
    val Dot = 6.dp
    val ActiveDot = Dot * 3
    val SwipeReach = 28.dp
}

/** Axis geometry is independent of page gutters and adapts to larger labels. */
internal object NumberLineMetrics {
    val Height = 64.dp
    val Start = 10.dp
    val End = 34.dp
    val Ink = 1.5.dp
    val Band = 5.dp
    val ArrowHead = 9.dp
    val PointRadius = 5.dp
    val SelectionRadius = 14.dp
    const val AxisFraction = 0.66f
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
    const val GuideScrim = 0.92f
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
