package org.rustmath.ui.theme

import androidx.compose.material3.ColorScheme
import androidx.compose.runtime.Immutable
import androidx.compose.ui.Modifier
import androidx.compose.ui.draw.drawWithContent
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.graphics.compositeOver
import kotlin.math.abs
import kotlin.math.max
import kotlin.math.min
import kotlin.math.pow

/** WCAG 2.1 AA minimum contrast for normal-size text. */
const val WCAG_AA_TEXT_CONTRAST: Float = 4.5f

private fun linearize(channel: Float): Double {
    val c = channel.toDouble()
    return if (c <= 0.04045) c / 12.92 else ((c + 0.055) / 1.055).pow(2.4)
}

/** Exact WCAG 2.1 relative luminance of an opaque sRGB color. */
fun wcagRelativeLuminance(color: Color): Float =
    (0.2126 * linearize(color.red) + 0.7152 * linearize(color.green) + 0.0722 * linearize(color.blue)).toFloat()

/** WCAG 2.1 contrast ratio in `[1, 21]`; translucent [a] is composited over [b] first. */
fun wcagContrastRatio(a: Color, b: Color): Float {
    val fg = if (a.alpha < 1f) a.compositeOver(b) else a
    val la = wcagRelativeLuminance(fg)
    val lb = wcagRelativeLuminance(b)
    return (max(la, lb) + 0.05f) / (min(la, lb) + 0.05f)
}

/** Picks whichever of [dark] / [light] has the higher true contrast against [background]. */
fun bestForeground(
    background: Color,
    dark: Color = Color.Black,
    light: Color = Color.White,
): Color = if (wcagContrastRatio(dark, background) >= wcagContrastRatio(light, background)) dark else light

/** Keeps [preferred] when it already meets [minRatio]; otherwise falls back to [bestForeground]. */
fun ensureForeground(
    background: Color,
    preferred: Color,
    minRatio: Float = WCAG_AA_TEXT_CONTRAST,
): Color = if (wcagContrastRatio(preferred, background) >= minRatio) preferred else bestForeground(background)

/** Hue in degrees `[0, 360)`, saturation and lightness in `[0, 1]`. */
@Immutable
data class Hsl(val hue: Float, val saturation: Float, val lightness: Float)

fun Color.toHsl(): Hsl {
    val r = red
    val g = green
    val b = blue
    val maxC = max(r, max(g, b))
    val minC = min(r, min(g, b))
    val l = (maxC + minC) / 2f
    val d = maxC - minC
    if (d < 1e-6f) return Hsl(0f, 0f, l)
    val s = d / (1f - abs(2f * l - 1f))
    val h = when (maxC) {
        r -> 60f * (((g - b) / d) % 6f)
        g -> 60f * ((b - r) / d + 2f)
        else -> 60f * ((r - g) / d + 4f)
    }
    return Hsl((h + 360f) % 360f, s.coerceIn(0f, 1f), l)
}

fun Hsl.toColor(alpha: Float = 1f): Color =
    Color.hsl(hue.coerceIn(0f, 359.999f), saturation.coerceIn(0f, 1f), lightness.coerceIn(0f, 1f), alpha)

/** Cohesive accent/container/surface ramp derived from one seed, with contrast-safe on-colors. */
@Immutable
data class FluidTonalPalette(
    val accent: Color,
    val onAccent: Color,
    val container: Color,
    val onContainer: Color,
    val surface: Color,
    val onSurface: Color,
)

/**
 * Derives a tonal ramp by shifting lightness and clamping saturation of a single [seed] so
 * greyscale seeds keep a subtle tint and neon seeds never clip.
 */
fun fluidPaletteFromSeed(seed: Color, dark: Boolean): FluidTonalPalette {
    val hsl = seed.toHsl()
    val sat = hsl.saturation.coerceIn(0.25f, 0.85f)
    val accent = Hsl(hsl.hue, sat, if (dark) 0.72f else 0.40f).toColor()
    val container = Hsl(hsl.hue, sat * 0.55f, if (dark) 0.26f else 0.90f).toColor()
    val surface = Hsl(hsl.hue, sat * 0.35f, if (dark) 0.11f else 0.97f).toColor()
    return FluidTonalPalette(
        accent = accent,
        onAccent = bestForeground(accent),
        container = container,
        onContainer = bestForeground(container),
        surface = surface,
        onSurface = bestForeground(surface),
    )
}

/** Raises every on-color pair of the scheme to at least [minRatio] while keeping tuned values. */
fun ColorScheme.withGuaranteedContrast(minRatio: Float = WCAG_AA_TEXT_CONTRAST): ColorScheme = copy(
    onPrimary = ensureForeground(primary, onPrimary, minRatio),
    onPrimaryContainer = ensureForeground(primaryContainer, onPrimaryContainer, minRatio),
    onSecondary = ensureForeground(secondary, onSecondary, minRatio),
    onSecondaryContainer = ensureForeground(secondaryContainer, onSecondaryContainer, minRatio),
    onTertiary = ensureForeground(tertiary, onTertiary, minRatio),
    onTertiaryContainer = ensureForeground(tertiaryContainer, onTertiaryContainer, minRatio),
    onError = ensureForeground(error, onError, minRatio),
    onErrorContainer = ensureForeground(errorContainer, onErrorContainer, minRatio),
    onBackground = ensureForeground(background, onBackground, minRatio),
    onSurface = ensureForeground(surface, onSurface, minRatio),
    onSurfaceVariant = ensureForeground(surfaceVariant, onSurfaceVariant, minRatio),
    inverseOnSurface = ensureForeground(inverseSurface, inverseOnSurface, minRatio),
)

/** Applies presence (alpha) to a fixed hue so fades never drift through muddy grey. */
fun Color.withPresence(presence: Float): Color = copy(alpha = alpha * presence.coerceIn(0f, 1f))

/**
 * Draws a colored wash over the content whose hue stays fixed while only its presence
 * animates; [presence] is read in the draw phase.
 */
fun Modifier.washOverlay(hue: Color, presence: () -> Float): Modifier = drawWithContent {
    drawContent()
    val p = presence()
    if (p > 0.001f) drawRect(hue.withPresence(p))
}
