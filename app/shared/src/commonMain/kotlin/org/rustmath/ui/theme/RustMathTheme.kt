package org.rustmath.ui.theme

import androidx.compose.foundation.isSystemInDarkTheme
import androidx.compose.material3.ColorScheme
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.darkColorScheme
import androidx.compose.material3.lightColorScheme
import androidx.compose.runtime.Composable
import androidx.compose.runtime.CompositionLocalProvider
import androidx.compose.runtime.remember
import androidx.compose.runtime.staticCompositionLocalOf
import androidx.compose.ui.graphics.Color
import org.rustmath.ui.glass.LocalGlassTier
import org.rustmath.ui.glass.rememberPlatformGlassTier

/** Resolved light/dark mode matching the active [RustMathTheme] (not just system default). */
val LocalIsDarkTheme = staticCompositionLocalOf { false }

enum class ThemeMode {
    SYSTEM,
    LIGHT,
    DARK,
}

internal val RustMathLightColors = lightColorScheme(
    primary = Color(0xFFB3261E),
    onPrimary = Color(0xFFFFFFFF),
    primaryContainer = Color(0xFFFFDAD6),
    onPrimaryContainer = Color(0xFF410002),
    secondary = Color(0xFF5D5F5F),
    onSecondary = Color(0xFFFFFFFF),
    secondaryContainer = Color(0xFFE2E2E2),
    onSecondaryContainer = Color(0xFF1A1C1C),
    tertiary = Color(0xFF146C2E),
    onTertiary = Color(0xFFFFFFFF),
    tertiaryContainer = Color(0xFFC4EED0),
    onTertiaryContainer = Color(0xFF072711),
    background = Color(0xFFFCFCFC),
    onBackground = Color(0xFF1C1B1F),
    surface = Color(0xFFFCFCFC),
    onSurface = Color(0xFF1C1B1F),
    surfaceVariant = Color(0xFFF2F0F4),
    onSurfaceVariant = Color(0xFF49454F),
    surfaceContainerLowest = Color(0xFFFFFFFF),
    surfaceContainerLow = Color(0xFFF6F5F8),
    surfaceContainer = Color(0xFFF0EFF2),
    surfaceContainerHigh = Color(0xFFEAE8EC),
    surfaceContainerHighest = Color(0xFFE4E2E6),
    inverseSurface = Color(0xFF303136),
    inverseOnSurface = Color(0xFFF3F2F5),
    inversePrimary = Color(0xFFFFB4AB),
    surfaceBright = Color(0xFFFFFFFF),
    surfaceDim = Color(0xFFDEDFE3),
    scrim = Color.Black,
    outline = Color(0xFF71717A),
    outlineVariant = Color(0xFFCAC4D0),
).withStatusColors(dark = false)

internal val RustMathDarkColors = darkColorScheme(
    primary = Color(0xFFFFB4AB),
    onPrimary = Color(0xFF690005),
    primaryContainer = Color(0xFF93000A),
    onPrimaryContainer = Color(0xFFFFDAD6),
    secondary = Color(0xFFC6C6C6),
    onSecondary = Color(0xFF2F3131),
    secondaryContainer = Color(0xFF454747),
    onSecondaryContainer = Color(0xFFE2E2E2),
    tertiary = Color(0xFF81C995),
    onTertiary = Color(0xFF003915),
    tertiaryContainer = Color(0xFF005321),
    onTertiaryContainer = Color(0xFFC4EED0),
    background = Color(0xFF121316),
    onBackground = Color(0xFFE5E1E6),
    surface = Color(0xFF121316),
    onSurface = Color(0xFFE5E1E6),
    surfaceVariant = Color(0xFF2B2930),
    onSurfaceVariant = Color(0xFFCAC4D0),
    surfaceContainerLowest = Color(0xFF0D0E11),
    surfaceContainerLow = Color(0xFF1B1C20),
    surfaceContainer = Color(0xFF202126),
    surfaceContainerHigh = Color(0xFF2A2B30),
    surfaceContainerHighest = Color(0xFF35363C),
    inverseSurface = Color(0xFFE5E1E6),
    inverseOnSurface = Color(0xFF232429),
    inversePrimary = Color(0xFFB3261E),
    surfaceBright = Color(0xFF39393F),
    surfaceDim = Color(0xFF121316),
    scrim = Color.Black,
    outline = Color(0xFFA1A1AA),
    outlineVariant = Color(0xFF49454F),
).withStatusColors(dark = true)

@Composable
expect fun platformDynamicColorScheme(darkTheme: Boolean): ColorScheme?

@Composable
fun RustMathTheme(
    themeMode: ThemeMode = ThemeMode.SYSTEM,
    useDynamicColor: Boolean = false,
    content: @Composable () -> Unit,
) {
    val darkTheme = when (themeMode) {
        ThemeMode.SYSTEM -> isSystemInDarkTheme()
        ThemeMode.LIGHT -> false
        ThemeMode.DARK -> true
    }
    val dynamic = if (useDynamicColor) platformDynamicColorScheme(darkTheme) else null
    val baseScheme = remember(dynamic, darkTheme) {
        dynamic?.withStatusColors(darkTheme) ?: if (darkTheme) RustMathDarkColors else RustMathLightColors
    }
    // Tuned palettes keep their identity; only on-colors failing WCAG AA are corrected.
    val colorScheme = remember(baseScheme) { baseScheme.withGuaranteedContrast() }
    val semantic = remember(colorScheme, darkTheme) { colorScheme.semanticColors(darkTheme) }

    val glassTier = rememberPlatformGlassTier()

    CompositionLocalProvider(
        LocalSemanticColors provides semantic,
        LocalIsDarkTheme provides darkTheme,
        LocalGlassTier provides glassTier,
    ) {
        MaterialTheme(
            colorScheme = colorScheme,
            typography = RustMathTypography,
            shapes = RustMathShapes,
            content = content,
        )
    }
}
