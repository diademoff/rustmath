package org.rustmath.ui.math

import kotlin.math.abs
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class FormulaViewportMathTest {
    @Test
    fun fontScalerHysteresisShrinksAndGrowsWithoutOscillating() {
        val base = FormulaFontScaler.BASE_FONT_SP
        assertEquals(base, FormulaFontScaler.nextFontSp(base, 940, 1000, isEmpty = false))

        val shrunk = FormulaFontScaler.nextFontSp(base, 1200, 1000, isEmpty = false)
        assertTrue(shrunk < base && shrunk >= FormulaFontScaler.MIN_FONT_SP, "Expected shrink: $shrunk")

        // Dead band (70%..95%) never bounces back up.
        assertEquals(shrunk, FormulaFontScaler.nextFontSp(shrunk, 850, 1000, isEmpty = false))
        assertEquals(shrunk, FormulaFontScaler.nextFontSp(shrunk, 710, 1000, isEmpty = false))

        // Below 70% grows smoothly toward base.
        val grown = FormulaFontScaler.nextFontSp(shrunk, 600, 1000, isEmpty = false)
        assertTrue(grown > shrunk && grown <= base, "Expected growth: $grown")

        // Floor at MIN_FONT_SP and instant reset when empty.
        assertEquals(FormulaFontScaler.MIN_FONT_SP, FormulaFontScaler.nextFontSp(base, 5000, 1000, isEmpty = false))
        assertEquals(base, FormulaFontScaler.nextFontSp(FormulaFontScaler.MIN_FONT_SP, 10, 1000, isEmpty = true))
    }

    @Test
    fun fontScalerSettleGuardBlocksMidAnimationDoubleShrink() {
        assertFalse(FormulaFontScaler.isSettled(measuredAtFontSp = 28.0f, targetFontSp = 24.0f))
        assertTrue(FormulaFontScaler.isSettled(measuredAtFontSp = 24.05f, targetFontSp = 24.0f))
        assertTrue(FormulaFontScaler.isSettled(measuredAtFontSp = 24.0f, targetFontSp = 24.0f))
    }

    @Test
    fun scaleForSeparatesFractionDepthFromScriptLevel() {
        val root = FormulaLayoutMetrics.scaleFor(depth = 0, scriptLevel = 0)
        val script1 = FormulaLayoutMetrics.scaleFor(depth = 0, scriptLevel = 1)
        val script2 = FormulaLayoutMetrics.scaleFor(depth = 0, scriptLevel = 2)
        val fracBase = FormulaLayoutMetrics.scaleFor(depth = 1, scriptLevel = 0)
        val fracScript1 = FormulaLayoutMetrics.scaleFor(depth = 1, scriptLevel = 1)

        assertEquals(1.0f, root)
        assertEquals(0.70f, script1)
        assertEquals(0.55f, script2)
        // First-level script inside a fraction numerator must be 70% of the numerator's base, not script-of-script!
        assertTrue(abs(fracScript1 - fracBase * 0.70f) <= 0.001f, "Expected ~${fracBase * 0.70f}, got $fracScript1")
        assertTrue(fracScript1 > script2)
    }

    @Test
    fun caretScrollTargetKeepsMarginAndClamps() {
        assertEquals(100, computeCaretScrollTarget(200f, 203f, 100, 400, 600, 48f))
        assertEquals(168, computeCaretScrollTarget(517f, 520f, 100, 400, 600, 48f))
        assertEquals(62, computeCaretScrollTarget(110f, 113f, 100, 400, 600, 48f))
        assertEquals(0, computeCaretScrollTarget(10f, 12f, 100, 400, 600, 48f))
        assertEquals(600, computeCaretScrollTarget(990f, 992f, 100, 400, 600, 48f))
    }
}
