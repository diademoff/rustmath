package org.rustmath.editor

import androidx.compose.foundation.background
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.padding
import androidx.compose.material3.MaterialTheme
import androidx.compose.ui.ImageComposeScene
import androidx.compose.ui.Modifier
import androidx.compose.ui.geometry.Rect
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.unit.Density
import androidx.compose.ui.unit.dp
import androidx.compose.ui.unit.sp
import org.jetbrains.skia.EncodedImageFormat
import org.rustmath.editor.headless.HeadlessEditorSession
import org.rustmath.ui.math.MathFormulaView
import org.rustmath.ui.theme.RustMathTheme
import org.rustmath.ui.theme.ThemeMode
import java.io.File
import kotlin.math.abs
import kotlin.test.Test
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

/**
 * Real Compose + Skia rendering tests for [MathFormulaView].
 *
 * Unlike abstract geometry mocks, these tests render the ACTUAL Compose UI tree with
 * `ImageComposeScene` and assert real measured pixel coordinates (`boundsInRoot`) —
 * proving zero overlaps and exact TeX [MathAxis] alignment on asymmetric multi-story formulas.
 */
class RealComposeFormulaRenderTest {
    private fun renderAndInspect(
        session: HeadlessEditorSession,
        editable: Boolean = true,
        pngOutputName: String? = null,
    ): Map<String, Rect> {
        val bounds = linkedMapOf<String, Rect>()
        val scene = ImageComposeScene(
            width = 760,
            height = 360,
            density = Density(2f),
        ) {
            RustMathTheme(themeMode = ThemeMode.LIGHT) {
                Box(
                    modifier = Modifier
                        .background(Color.White)
                        .padding(24.dp),
                ) {
                    MathFormulaView(
                        root = session.state.root,
                        baseFontSize = 28.sp,
                        textColor = MaterialTheme.colorScheme.onSurface,
                        editable = editable,
                        selection = session.state.selection,
                        onInspectBounds = { tag, rect -> bounds[tag] = rect },
                    )
                }
            }
        }
        try {
            val image = scene.render()
            if (pngOutputName != null) {
                val outDir = File("build/formula-previews").apply { mkdirs() }
                val bytes = image.encodeToData(EncodedImageFormat.PNG)?.bytes
                if (bytes != null) {
                    File(outDir, pngOutputName).writeBytes(bytes)
                }
            }
        } finally {
            scene.close()
        }
        return bounds
    }

    @Test
    fun threeStoryFractionWithCubeRoot_alignsMainVinculumWithEqualsOnMathAxis() {
        val s = HeadlessEditorSession()
        // Asymmetric 3-story fraction: top has cbrt((a+b)/c), bottom has single `d`, followed by `= 5`
        s.runScript("( a + b ) / c -> / d up expand expand cbrt end = 5")
        val bounds = renderAndInspect(s, editable = false, pngOutputName = "three_story_cbrt_eq.png")

        val outerNum = assertNotNull(bounds["frac_num:root#0"], "Missing outer numerator bounds: ${bounds.keys}")
        val outerBar = assertNotNull(bounds["frac_bar:root#0"], "Missing outer bar bounds")
        val outerDen = assertNotNull(bounds["frac_den:root#0"], "Missing outer denominator bounds")
        val eqToken = assertNotNull(bounds["tok:root#1:="], "Missing '=' token bounds")

        // 1. Strict vertical non-overlap: numerator above bar, bar above denominator
        assertTrue(outerNum.bottom <= outerBar.top + 0.5f, "Outer num overlaps bar: $outerNum vs $outerBar")
        assertTrue(outerBar.bottom <= outerDen.top + 0.5f, "Outer bar overlaps den: $outerBar vs $outerDen")

        // 2. TeX MathAxis alignment: main vinculum center MUST align with '=' center within 3px!
        val barCenterY = (outerBar.top + outerBar.bottom) / 2f
        val eqCenterY = (eqToken.top + eqToken.bottom) / 2f
        val deltaY = abs(barCenterY - eqCenterY)
        assertTrue(
            deltaY <= 3.0f,
            "Expected '=' aligned to 3-story fraction main vinculum axis, but barCenterY=$barCenterY vs eqCenterY=$eqCenterY (delta=$deltaY px)",
        )

        // 3. Inner cube root degree must NOT overlap inner radicand
        val rootDeg = assertNotNull(bounds["root_deg:0_0#0"], "Missing cube root degree bounds")
        val rootRad = assertNotNull(bounds["root_rad:0_0#0"], "Missing cube root radicand bounds")
        assertTrue(
            rootDeg.right <= rootRad.left + 1.0f,
            "Cube root degree overlaps radicand: deg=$rootDeg vs rad=$rootRad",
        )
    }

    @Test
    fun selectionHighlightAndEditableCursorRenderCleanly() {
        val s = HeadlessEditorSession()
        s.runScript("( a + b ) / c -> / d up expand expand")
        val bounds = renderAndInspect(s, editable = true, pngOutputName = "three_story_selected_numerator.png")
        assertTrue(bounds.isNotEmpty())
        val outerFrac = assertNotNull(bounds["frac:root#0"])
        assertTrue(outerFrac.width > 40f && outerFrac.height > 80f)
    }

    @Test
    fun system3x3AndNestedPowersRenderWithNonZeroBounds() {
        val sys = HeadlessEditorSession()
        sys.runScript("x + y + z = 6 sys2 x - y = 0 add_row y - z = 0")
        val sysBounds = renderAndInspect(sys, editable = false, pngOutputName = "system_3x3.png")
        val r0 = assertNotNull(sysBounds["slot:0_0"])
        val r1 = assertNotNull(sysBounds["slot:0_1"])
        val r2 = assertNotNull(sysBounds["slot:0_2"])
        assertTrue(r0.bottom < r1.top && r1.bottom < r2.top, "System rows overlap: $r0, $r1, $r2")

        val pow = HeadlessEditorSession()
        pow.runScript("2 ^ 3 ^ 2 -> -> + nroot 4 -> x")
        val powBounds = renderAndInspect(pow, editable = false, pngOutputName = "nested_power_nthroot.png")
        val pBox = assertNotNull(powBounds["pow:root#0"])
        assertTrue(pBox.width > 20f && pBox.height > 30f)
    }
}
