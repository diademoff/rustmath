package org.rustmath.ui.theme

import androidx.compose.material3.ColorScheme
import androidx.compose.runtime.Immutable
import androidx.compose.runtime.staticCompositionLocalOf
import androidx.compose.ui.graphics.Color
import kotlin.math.abs

/** Opaque pairs keep nested formula highlights independent of their parent's fill. */
@Immutable
internal data class FluidTone(val ink: Color, val container: Color)

@Immutable
internal data class FluidSemanticColors(
    val success: FluidTone,
    val warning: FluidTone,
    val error: FluidTone,
    val positive: FluidTone,
    val negative: FluidTone,
    val added: FluidTone,
    val removed: FluidTone,
    val changed: FluidTone,
    val substituted: FluidTone,
    val raisedSurface: Color,
    val series: List<Color>,
)

private val lightError = FluidTone(Color(0xFF991354), Color(0xFFFFDBE9))
private val darkError = FluidTone(Color(0xFFFFA6CE), Color(0xFF580C34))

/** Wallpaper palettes can pick a berry accent. Keep errors distinct in that case too. */
internal fun ColorScheme.withStatusColors(dark: Boolean): ColorScheme {
    val standard = if (dark) darkError else lightError
    val difference = abs(primary.toHsl().hue - standard.ink.toHsl().hue)
    val tone = when {
        minOf(difference, 360f - difference) >= 24f -> standard
        dark -> FluidTone(Color(0xFFFFB38B), Color(0xFF5C1F00))
        else -> FluidTone(Color(0xFF962F00), Color(0xFFFFE1D2))
    }
    return copy(
        error = tone.ink,
        onError = bestForeground(tone.ink),
        errorContainer = tone.container,
        onErrorContainer = tone.ink,
    )
}

internal fun ColorScheme.semanticColors(dark: Boolean): FluidSemanticColors {
    val success = if (dark) FluidTone(Color(0xFF80DFB0), Color(0xFF093E30))
        else FluidTone(Color(0xFF00583E), Color(0xFFD1F5E4))
    val warning = if (dark) FluidTone(Color(0xFFFFD978), Color(0xFF493508))
        else FluidTone(Color(0xFF684900), Color(0xFFFFEDBA))
    val positive = if (dark) FluidTone(Color(0xFF9CD0FF), Color(0xFF103760))
        else FluidTone(Color(0xFF004D90), Color(0xFFD5EBFF))
    val negative = if (dark) FluidTone(Color(0xFFFFBE88), Color(0xFF542709))
        else FluidTone(Color(0xFF833700), Color(0xFFFFE0C6))
    val changed = if (dark) FluidTone(Color(0xFFD1BAFF), Color(0xFF402469))
        else FluidTone(Color(0xFF5A3196), Color(0xFFEDE0FF))
    val error = FluidTone(error, errorContainer)
    return FluidSemanticColors(
        success = success,
        warning = warning,
        error = error,
        positive = positive,
        negative = negative,
        added = success,
        removed = if (dark) darkError else lightError,
        changed = changed,
        substituted = positive,
        raisedSurface = if (dark) surfaceContainerHighest else surfaceContainerLowest,
        // Blue and vermilion first. Curves also use distinct line patterns.
        series = listOf(positive.ink, negative.ink, success.ink, changed.ink, error.ink),
    )
}

internal val LocalSemanticColors = staticCompositionLocalOf {
    RustMathLightColors.semanticColors(dark = false)
}
