package org.rustmath.editor

import androidx.compose.foundation.background
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.padding
import androidx.compose.material3.MaterialTheme
import androidx.compose.ui.ImageComposeScene
import androidx.compose.ui.Modifier
import androidx.compose.ui.geometry.Offset
import androidx.compose.ui.geometry.Rect
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.unit.Density
import androidx.compose.ui.unit.dp
import androidx.compose.ui.unit.sp
import org.jetbrains.skia.EncodedImageFormat
import org.rustmath.editor.headless.HeadlessEditorSession
import org.rustmath.editor.model.Cursor
import org.rustmath.editor.model.Selection
import org.rustmath.editor.model.SlotPath
import org.rustmath.ui.math.CaretMap
import org.rustmath.ui.math.MathFormulaView
import org.rustmath.ui.theme.RustMathTheme
import org.rustmath.ui.theme.ThemeMode
import java.io.File
import kotlin.math.abs
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

/**
 * Real Compose + Skia rendering and layout-invariance tests for [MathFormulaView].
 */
class RealComposeFormulaRenderTest {
    private fun renderAndInspect(
        session: HeadlessEditorSession,
        editable: Boolean = true,
        selection: Selection = session.state.selection,
        caretMap: CaretMap = CaretMap(),
        pngOutputName: String? = null,
    ): Map<String, Rect> {
        val bounds = linkedMapOf<String, Rect>()
        val scene = ImageComposeScene(width = 760, height = 360, density = Density(2f)) {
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
                        selection = selection,
                        caretMap = caretMap,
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
                if (bytes != null) File(outDir, pngOutputName).writeBytes(bytes)
            }
        } finally {
            scene.close()
        }
        return bounds
    }

    @Test
    fun threeStoryFractionWithCubeRoot_alignsMainVinculumWithEqualsOnMathAxis() {
        val s = HeadlessEditorSession()
        s.runScript("( a + b ) / c -> / d up expand expand cbrt end = 5")
        val bounds = renderAndInspect(s, editable = false, pngOutputName = "three_story_cbrt_eq.png")

        val outerNum = assertNotNull(bounds["frac_num:root#0"], "Missing outer numerator bounds: ${bounds.keys}")
        val outerBar = assertNotNull(bounds["frac_bar:root#0"], "Missing outer bar bounds")
        val outerDen = assertNotNull(bounds["frac_den:root#0"], "Missing outer denominator bounds")
        val eqToken = assertNotNull(bounds["tok:root#1:="], "Missing '=' token bounds")

        assertTrue(outerNum.bottom <= outerBar.top + 0.5f, "Outer num overlaps bar: $outerNum vs $outerBar")
        assertTrue(outerBar.bottom <= outerDen.top + 0.5f, "Outer bar overlaps den: $outerBar vs $outerDen")

        val barCenterY = (outerBar.top + outerBar.bottom) / 2f
        val eqCenterY = (eqToken.top + eqToken.bottom) / 2f
        assertTrue(abs(barCenterY - eqCenterY) <= 3.0f, "Expected '=' aligned to bar: barY=$barCenterY eqY=$eqCenterY")

        val rootDeg = assertNotNull(bounds["root_deg:0_0#0"], "Missing cube root degree bounds")
        val rootRad = assertNotNull(bounds["root_rad:0_0#0"], "Missing cube root radicand bounds")
        assertTrue(rootDeg.right <= rootRad.left + 1.0f, "Cube root degree overlaps radicand: $rootDeg vs $rootRad")
    }

    @Test
    fun selectionHighlightAndEditableCursorRenderCleanly() {
        val s = HeadlessEditorSession()
        s.runScript("( a + b ) / c -> / d up expand expand")
        val bounds = renderAndInspect(s, editable = true, pngOutputName = "three_story_selected_numerator.png")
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
        val supBox = assertNotNull(powBounds["sup:root#1"])
        assertTrue(supBox.width > 12f && supBox.height > 16f)
    }

    @Test
    fun zeroLayoutShiftAcrossCursorMovesAndSelections() {
        val s = HeadlessEditorSession()
        s.runScript("( x ^ 2 -> + 1 ) / ( y - 3 ) -> = sqrt z")
        val rootPath = SlotPath()
        val numPath = rootPath.child(0, 0)
        val denPath = rootPath.child(0, 1)
        val supExpPath = numPath.child(1, 0)
        val sqrtPath = rootPath.child(2, 1)

        val states = listOf(
            Selection.collapsed(rootPath, 0),
            Selection.collapsed(rootPath, s.state.root.size),
            Selection.collapsed(numPath, 0),
            Selection.collapsed(numPath, 2),
            Selection.collapsed(supExpPath, 1),
            Selection.collapsed(denPath, 1),
            Selection.collapsed(sqrtPath, 1),
            Selection(Cursor(numPath, 0), Cursor(numPath, 3)),
            Selection(Cursor(rootPath, 0), Cursor(rootPath, s.state.root.size)),
        )

        val baseline = renderAndInspect(s, editable = true, selection = states.first())
        assertTrue(baseline.isNotEmpty())

        for (sel in states.drop(1)) {
            val current = renderAndInspect(s, editable = true, selection = sel)
            assertEquals(baseline.keys, current.keys, "Measured tag set changed for selection=$sel")
            for ((tag, expected) in baseline) {
                val actual = assertNotNull(current[tag], "Missing tag $tag for selection=$sel")
                val maxDelta = maxOf(
                    abs(expected.left - actual.left),
                    abs(expected.top - actual.top),
                    abs(expected.right - actual.right),
                    abs(expected.bottom - actual.bottom),
                )
                assertTrue(maxDelta <= 0.01f, "Layout shift for tag=$tag sel=$sel: delta=$maxDelta px")
            }
        }
    }

    @Test
    fun everyAnchorInRenderedFormulaSuiteHitsItselfOnFrame1() {
        val scripts = listOf(
            "x ^ 2 -> + a /",
            "1 / x + 1 + y + 2",
            "intdef 0 -> 1 -> x sq",
            "log 2 -> x",
            "lim 0 -> sin x",
            "nroot 3 -> x",
            "/",
        )
        for (script in scripts) {
            val s = HeadlessEditorSession()
            s.runScript(script)
            val caretMap = CaretMap()
            renderAndInspect(s, editable = true, caretMap = caretMap)

            val anchors = caretMap.allAnchors()
            assertTrue(anchors.isNotEmpty(), "No anchors published on Frame 1 for '$script'")
            for (anchor in anchors) {
                val expected = Cursor(anchor.path, anchor.index)
                val hit = caretMap.hitTest(Offset(anchor.x, anchor.midY))
                assertEquals(expected, hit, "Anchor self-hit failed for script='$script' anchor=$anchor")
            }
        }
    }
}
