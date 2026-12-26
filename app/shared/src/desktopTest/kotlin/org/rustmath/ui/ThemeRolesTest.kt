package org.rustmath.ui

import androidx.compose.material3.MaterialTheme
import androidx.compose.ui.ImageComposeScene
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.graphics.compositeOver
import androidx.compose.ui.text.font.FontFamily
import kotlin.math.abs
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue
import org.rustmath.model.DiffRoleDto
import org.rustmath.model.LocaleDto
import org.rustmath.model.RootVerdictDto
import org.rustmath.model.SignValueDto
import org.rustmath.ui.i18n.uiStringsFor
import org.rustmath.ui.math.highlight
import org.rustmath.ui.screens.signTone
import org.rustmath.ui.screens.verdictTone
import org.rustmath.ui.theme.FluidEmphasis
import org.rustmath.ui.theme.RustMathDarkColors
import org.rustmath.ui.theme.RustMathLightColors
import org.rustmath.ui.theme.RustMathTheme
import org.rustmath.ui.theme.SmoothCornerShape
import org.rustmath.ui.theme.ThemeMode
import org.rustmath.ui.theme.semanticColors
import org.rustmath.ui.theme.toHsl
import org.rustmath.ui.theme.wcagContrastRatio
import org.rustmath.ui.theme.wcagRelativeLuminance
import org.rustmath.ui.theme.withGuaranteedContrast
import org.rustmath.ui.theme.withStatusColors

class ThemeRolesTest {
    private fun assertSeparated(a: Color, b: Color) {
        val delta = abs(a.toHsl().hue - b.toHsl().hue)
        assertTrue(minOf(delta, 360f - delta) >= 24f, "Insufficient hue separation: $a / $b")
    }

    private fun assertReadable(ink: Color, background: Color) {
        val contrast = wcagContrastRatio(ink, background)
        assertTrue(contrast >= 4.5f, "Contrast = $contrast for $ink on $background")
    }

    @Test
    fun errorsAndAccentsAreDistinctInBothThemes() {
        for (mode in listOf(ThemeMode.LIGHT, ThemeMode.DARK)) {
            val scene = ImageComposeScene(width = 80, height = 80) {
                RustMathTheme(mode) {
                    val scheme = MaterialTheme.colorScheme
                    assertSeparated(scheme.primary, scheme.error)
                    assertReadable(scheme.onError, scheme.error)
                    assertReadable(scheme.onErrorContainer, scheme.errorContainer)
                    assertReadable(scheme.inverseOnSurface, scheme.inverseSurface)
                }
            }
            try {
                scene.render(0L).close()
            } finally {
                scene.close()
            }
        }
    }

    @Test
    fun materialControlsUseTheAppShapesAndTypeScale() {
        val scene = ImageComposeScene(width = 80, height = 80) {
            RustMathTheme(ThemeMode.LIGHT) {
                val shapes = MaterialTheme.shapes
                for (shape in listOf(shapes.extraSmall, shapes.small, shapes.medium, shapes.large, shapes.extraLarge)) {
                    assertTrue(shape is SmoothCornerShape)
                }
                with(MaterialTheme.typography) {
                    val styles = listOf(
                        displayLarge, displayMedium, displaySmall, headlineLarge, headlineMedium, headlineSmall,
                        titleLarge, titleMedium, titleSmall, bodyLarge, bodyMedium, bodySmall,
                        labelLarge, labelMedium, labelSmall,
                    )
                    for (style in styles) {
                        assertEquals(FontFamily.SansSerif, style.fontFamily)
                        assertTrue(style.fontSize.value >= 11f && style.lineHeight > style.fontSize)
                    }
                }
            }
        }
        try {
            scene.render(0L).close()
        } finally {
            scene.close()
        }
    }

    @Test
    fun semanticPairsRemainReadableUnderTheGuidedWash() {
        for ((dark, theme) in listOf(false to RustMathLightColors, true to RustMathDarkColors)) {
            val scheme = theme.withGuaranteedContrast()
            val roles = scheme.semanticColors(dark)
            val wash = scheme.background.copy(alpha = FluidEmphasis.InactiveWash)
            with(roles) {
                val pairs = listOf(success, warning, error, positive, negative, added, removed, changed, substituted)
                for ((ink, fill) in pairs) {
                    for (background in listOf(fill, scheme.surface, scheme.surfaceContainerLow, raisedSurface)) {
                        assertReadable(ink, background)
                        assertReadable(wash.compositeOver(ink), wash.compositeOver(background))
                    }
                }
                assertSeparated(success.ink, warning.ink)
                assertSeparated(warning.ink, error.ink)
                assertSeparated(success.ink, error.ink)
                assertSeparated(added.ink, removed.ink)
                assertSeparated(positive.ink, negative.ink)
                assertSeparated(positive.container, negative.container)
                assertSeparated(changed.ink, substituted.ink)
                assertSeparated(series[0], series[1])
                for (curve in series) assertTrue(wcagContrastRatio(curve, scheme.surface) >= 3f)
                if (dark) {
                    assertTrue(wcagRelativeLuminance(raisedSurface) > wcagRelativeLuminance(scheme.surfaceContainer))
                }
            }
            val keyPairs = listOf(
                scheme.onSurface to roles.raisedSurface,
                scheme.onSurface to scheme.surfaceContainerHigh,
                scheme.onSurface to scheme.surfaceContainerLow,
                scheme.onSecondaryContainer to scheme.secondaryContainer,
                scheme.onPrimaryContainer to scheme.primaryContainer,
            )
            for ((ink, fill) in keyPairs) assertReadable(FluidEmphasis.hintOn(fill, ink), fill)
            for (hue in 0 until 360 step 3) {
                val wallpaper = theme.copy(primary = Color.hsl(hue.toFloat(), 0.6f, if (dark) 0.8f else 0.4f))
                    .withStatusColors(dark)
                assertSeparated(wallpaper.primary, wallpaper.error)
                assertReadable(wallpaper.error, wallpaper.errorContainer)
                assertReadable(wallpaper.onError, wallpaper.error)
            }
        }
    }

    @Test
    fun mathRolesMatchMeaningInBothModes() {
        for ((dark, theme) in listOf(false to RustMathLightColors, true to RustMathDarkColors)) {
            with(theme.semanticColors(dark)) {
                assertEquals(success, verdictTone(RootVerdictDto.VALID))
                assertEquals(warning, verdictTone(RootVerdictDto.DOMAIN_VIOLATION))
                assertEquals(error, verdictTone(RootVerdictDto.EXTRANEOUS_MISMATCH))
                assertEquals(positive, signTone(SignValueDto.POS))
                assertEquals(negative, signTone(SignValueDto.NEG))
                assertEquals(added, highlight(DiffRoleDto.ADDED))
                assertEquals(removed, highlight(DiffRoleDto.REMOVED))
                assertEquals(removed, highlight(DiffRoleDto.CANCELLED))
                assertEquals(changed, highlight(DiffRoleDto.CHANGED))
                assertEquals(substituted, highlight(DiffRoleDto.SUBSTITUTED))
                assertEquals(null, highlight(DiffRoleDto.CONTEXT))
            }
        }
        for (locale in LocaleDto.entries) {
            val strings = uiStringsFor(locale)
            assertTrue(strings.previousStep.isNotBlank())
            assertTrue(strings.navigateBack.isNotBlank())
            assertTrue(strings.navigateBack != strings.previousStep)
        }
    }

    @Test
    fun metadataUsesLocalePunctuationAndCount() {
        val en = uiStringsFor(LocaleDto.EN)
        assertEquals("1 method available", en.methodsAvailable(1))
        assertEquals("2 methods available", en.methodsAvailable(2))
        assertEquals("1 verified step", en.verifiedStepsCount(1))
        assertEquals("0 verified steps", en.verifiedStepsCount(0))
        assertEquals("Domaine\u00A0: ", uiStringsFor(LocaleDto.FR).labelPrefix("Domaine"))
        assertEquals("定义域：", uiStringsFor(LocaleDto.ZH).labelPrefix("定义域"))
    }
}
