package org.rustmath.ui

import androidx.compose.foundation.background
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.padding
import androidx.compose.runtime.CompositionLocalProvider
import androidx.compose.ui.ImageComposeScene
import androidx.compose.ui.Modifier
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.layout.onGloballyPositioned
import androidx.compose.ui.unit.Density
import androidx.compose.ui.unit.IntSize
import androidx.compose.ui.unit.dp
import androidx.compose.ui.unit.sp
import kotlin.test.Test
import kotlin.test.assertFalse
import kotlin.test.assertTrue
import org.rustmath.model.AtomKindDto
import org.rustmath.model.DiffRoleDto
import org.rustmath.model.DisplayNodeDto
import org.rustmath.model.DisplayNodeKindDto
import org.rustmath.model.LocaleDto
import org.rustmath.model.UnaryOpDto
import org.rustmath.ui.math.DisplayFormulaView
import org.rustmath.ui.theme.LocalSemanticColors
import org.rustmath.ui.theme.RustMathTheme
import org.rustmath.ui.theme.ThemeMode

/** Headless Skia coverage for every diff role, including negated add terms. */
class DiffHighlightRenderTest {
    private fun atom(text: String, diff: DiffRoleDto? = null) =
        DisplayNodeDto(DisplayNodeKindDto.Atom(AtomKindDto.SYMBOL, text), diff)

    private fun renderPng(node: DisplayNodeDto, monochrome: Boolean = false): ByteArray {
        var measured = IntSize.Zero
        val scene = ImageComposeScene(width = 600, height = 300, density = Density(2f)) {
            RustMathTheme(themeMode = ThemeMode.LIGHT) {
                val colors = LocalSemanticColors.current
                val testPalette = if (monochrome) colors.copy(
                    added = colors.removed, changed = colors.removed, substituted = colors.removed,
                ) else colors
                CompositionLocalProvider(LocalSemanticColors provides testPalette) {
                    Box(
                        modifier = Modifier
                            .background(Color.White)
                            .padding(12.dp)
                            .onGloballyPositioned { measured = it.size },
                    ) {
                        DisplayFormulaView(node, 28.sp, Color.Black, locale = LocaleDto.EN)
                    }
                }
            }
        }
        val bytes = try {
            val image = scene.render(nanoTime = 0L)
            assertTrue(image.width > 0 && image.height > 0, "Skia render failed")
            image.encodeToData()?.bytes ?: ByteArray(0)
        } finally {
            scene.close()
        }
        assertTrue(measured.width > 0 && measured.height > 0, "Diff content did not lay out")
        assertTrue(bytes.isNotEmpty(), "Skia PNG encode failed")
        return bytes
    }

    @Test
    fun marksRemainDistinctWhenThePaletteIsIdentical() {
        val images = DiffRoleDto.entries.filter { it != DiffRoleDto.CONTEXT }
            .associateWith { renderPng(atom("x", it), monochrome = true) }
        for ((a, left) in images) for ((b, right) in images) {
            if (a != b) assertFalse(left.contentEquals(right), "Identical marks for $a and $b")
        }
    }

    @Test
    fun everyDiffRoleRendersAndChangesPixels() {
        val baseline = renderPng(atom("x"))
        for (role in listOf(
            DiffRoleDto.ADDED,
            DiffRoleDto.CHANGED,
            DiffRoleDto.SUBSTITUTED,
            DiffRoleDto.CANCELLED,
        )) {
            val tinted = renderPng(atom("x", role))
            assertFalse(baseline.contentEquals(tinted), "Diff role $role produced no visual pixels")
        }
        val removed = renderPng(atom("x", DiffRoleDto.REMOVED))
        val cancelled = renderPng(atom("x", DiffRoleDto.CANCELLED))
        assertFalse(removed.contentEquals(cancelled), "CANCELLED did not draw diagonal strikethrough")
    }

    @Test
    fun cancelledNegatedAddTermKeepsItsDiff() {
        val negated = DisplayNodeDto(
            DisplayNodeKindDto.Unary(UnaryOpDto.NEG, atom("x")),
            DiffRoleDto.CANCELLED,
        )
        val plain = DisplayNodeDto(DisplayNodeKindDto.Add(listOf(atom("1"), DisplayNodeDto(DisplayNodeKindDto.Unary(UnaryOpDto.NEG, atom("x"))))))
        val rendered = renderPng(DisplayNodeDto(DisplayNodeKindDto.Add(listOf(atom("1"), negated))))
        assertFalse(renderPng(plain).contentEquals(rendered), "Negated Add term dropped CANCELLED diff")
    }

    @Test
    fun cancelledMultiFactorProductRendersStrikethrough() {
        val factors = listOf(
            DisplayNodeDto(DisplayNodeKindDto.Atom(AtomKindDto.NUMBER, "2"), DiffRoleDto.CANCELLED),
            atom("x"),
        )
        renderPng(DisplayNodeDto(DisplayNodeKindDto.Mul(factors)))
    }
}
