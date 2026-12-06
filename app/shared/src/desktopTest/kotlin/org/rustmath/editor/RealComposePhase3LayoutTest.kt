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
import androidx.compose.ui.input.pointer.PointerEventType
import androidx.compose.ui.unit.Density
import androidx.compose.ui.unit.dp
import androidx.compose.ui.unit.sp
import org.rustmath.editor.engine.EditorCommand
import org.rustmath.editor.headless.HeadlessEditorSession
import org.rustmath.editor.model.Cursor
import org.rustmath.editor.model.SlotPath
import org.rustmath.model.LocaleDto
import org.rustmath.ui.math.CaretMap
import org.rustmath.ui.math.MathFormulaView
import org.rustmath.ui.theme.RustMathTheme
import org.rustmath.ui.theme.ThemeMode
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

/**
 * Real Compose + Skia verification of Phase 3 features:
 * 3-pass auto-sizing parens & raised postfix `Sup`, render-only ghost parens, missing-base `□²`,
 * localized `Binom`, aligned `MatrixNode`, editable canvas `+` pills, and hidden empty optional slots.
 */
class RealComposePhase3LayoutTest {
    private fun renderFormula(
        session: HeadlessEditorSession,
        editable: Boolean = true,
        locale: LocaleDto = LocaleDto.RU,
        caretMap: CaretMap = CaretMap(),
        onStructureAction: ((EditorCommand) -> Unit)? = null,
    ): Map<String, Rect> {
        val bounds = linkedMapOf<String, Rect>()
        val scene = ImageComposeScene(width = 780, height = 360, density = Density(2f)) {
            RustMathTheme(themeMode = ThemeMode.LIGHT) {
                Box(Modifier.background(Color.White).padding(24.dp)) {
                    MathFormulaView(
                        root = session.state.root,
                        baseFontSize = 28.sp,
                        textColor = MaterialTheme.colorScheme.onSurface,
                        editable = editable,
                        selection = session.state.selection,
                        highlightEmptySlots = true,
                        caretMap = caretMap,
                        locale = locale,
                        onStructureAction = onStructureAction,
                        onInspectBounds = { tag, rect -> bounds[tag] = rect },
                    )
                }
            }
        }
        try {
            scene.render(nanoTime = 0L)
        } finally {
            scene.close()
        }
        return bounds
    }

    @Test
    fun threePassLayoutAutoSizesParensAroundFractionAndRaisesSupAboveTallParen() {
        val shortParens = HeadlessEditorSession().apply { runScript("( x )") }
        val shortBounds = renderFormula(shortParens)
        val shortOpen = assertNotNull(shortBounds["tok:root#0:("])

        val tallParens = HeadlessEditorSession().apply { runScript("a / b -> sq") }
        val tallCaretMap = CaretMap()
        val tallBounds = renderFormula(tallParens, caretMap = tallCaretMap)
        val tallOpen = assertNotNull(tallBounds["tok:root#0:("])
        val tallClose = assertNotNull(tallBounds["tok:root#2:)"])
        val fracBox = assertNotNull(tallBounds["frac:root#1"])
        val supBox = assertNotNull(tallBounds["sup:root#3"])

        assertTrue(
            tallOpen.height > shortOpen.height * 1.4f,
            "Expected auto-sized '(' around fraction to grow taller: tall=${tallOpen.height} vs short=${shortOpen.height}",
        )
        assertTrue(tallClose.height >= fracBox.height - 1f, "Close paren height ${tallClose.height} < frac ${fracBox.height}")
        assertTrue(supBox.top < tallClose.top, "Expected Sup raised above top of tall ')': supTop=${supBox.top} vs closeTop=${tallClose.top}")

        // Every anchor in `(a/b)^2` must hit itself on Frame 1.
        for (anchor in tallCaretMap.allAnchors()) {
            assertEquals(Cursor(anchor.path, anchor.index), tallCaretMap.hitTest(Offset(anchor.x, anchor.midY)))
        }
    }

    @Test
    fun ghostParenRendersVisuallyWithoutAddingCaretAnchorAndMissingBaseHitsAnchorZero() {
        val ghostSession = HeadlessEditorSession().apply { runScript("( a + b") }
        val ghostMap = CaretMap()
        val ghostBounds = renderFormula(ghostSession, caretMap = ghostMap)
        assertNotNull(ghostBounds["ghost_close:root#0"], "Expected render-only ghost ')' for unclosed '('")
        // Root has 4 real children -> strictly 5 caret anchors (ghost ')' is NOT a caret position!).
        val rootAnchors = ghostMap.allAnchors().filter { it.path.isRoot }
        assertEquals(5, rootAnchors.size)

        val ghostOpenSession = HeadlessEditorSession().apply { runScript("a + b )") }
        val ghostOpenMap = CaretMap()
        val ghostOpenBounds = renderFormula(ghostOpenSession, caretMap = ghostOpenMap)
        assertNotNull(ghostOpenBounds["ghost_open:root#0"], "Expected render-only ghost '(' for unmatched ')'")
        assertEquals(5, ghostOpenMap.allAnchors().filter { it.path.isRoot }.size)

        val emptyBase = HeadlessEditorSession().apply { runScript("sq") }
        val emptyBaseMap = CaretMap()
        val emptyBaseBounds = renderFormula(emptyBase, caretMap = emptyBaseMap)
        val placeholder = assertNotNull(emptyBaseBounds["missing_base:root#0"])
        assertTrue(placeholder.width > 12f && placeholder.height > 16f)
        val anchor0 = assertNotNull(emptyBaseMap.anchorFor(Cursor(SlotPath(), 0)))
        assertEquals(Cursor(SlotPath(), 0), emptyBaseMap.hitTest(Offset(anchor0.x, anchor0.midY)))
    }

    @Test
    fun binomRendersInRuAndEnAndAllAnchorsSelfHit() {
        for (loc in listOf(LocaleDto.RU, LocaleDto.EN)) {
            val s = HeadlessEditorSession().apply { runScript("choose 5 -> 2 -> + perm 6 -> 3") }
            val map = CaretMap()
            val bounds = renderFormula(s, locale = loc, caretMap = map)
            assertNotNull(bounds["binom:root#0"], "Missing choose bounds in $loc")
            assertNotNull(bounds["binom:root#2"], "Missing perm bounds in $loc")
            for (anchor in map.allAnchors()) {
                assertEquals(Cursor(anchor.path, anchor.index), map.hitTest(Offset(anchor.x, anchor.midY)), "Self-hit failed in $loc")
            }
        }
    }

    @Test
    fun matrixAndSystemCanvasAddPillsDispatchActionsWhenEditableAndHideWhenReadOnly() {
        val matSession = HeadlessEditorSession().apply { runScript("mat 1 -> 2 -> 3 -> 4") }
        val dispatched = mutableListOf<EditorCommand>()
        val bounds = linkedMapOf<String, Rect>()
        val matMap = CaretMap()

        val scene = ImageComposeScene(width = 780, height = 360, density = Density(2f)) {
            RustMathTheme(themeMode = ThemeMode.LIGHT) {
                Box(Modifier.background(Color.White).padding(24.dp)) {
                    MathFormulaView(
                        root = matSession.state.root,
                        editable = true,
                        selection = matSession.state.selection,
                        caretMap = matMap,
                        onStructureAction = { dispatched.add(it) },
                        onInspectBounds = { tag, rect -> bounds[tag] = rect },
                    )
                }
            }
        }
        try {
            scene.render(nanoTime = 0L)
            val addCol = assertNotNull(bounds["add_col:root#0"], "Missing matrix +col pill")
            val addRow = assertNotNull(bounds["add_row:root#0"], "Missing matrix +row pill")
            // Pills must not register any extra slots in CaretMap (only root + 4 cells = 5 slots).
            assertEquals(5, matMap.allAnchors().map { it.path }.toSet().size)

            scene.sendPointerEvent(PointerEventType.Press, position = addCol.center, timeMillis = 100L)
            scene.sendPointerEvent(PointerEventType.Release, position = addCol.center, timeMillis = 120L)
            scene.render(nanoTime = 140_000_000L)
            assertTrue(dispatched.lastOrNull() is EditorCommand.AddMatrixCol)

            scene.sendPointerEvent(PointerEventType.Press, position = addRow.center, timeMillis = 200L)
            scene.sendPointerEvent(PointerEventType.Release, position = addRow.center, timeMillis = 220L)
            scene.render(nanoTime = 240_000_000L)
            assertTrue(dispatched.lastOrNull() is EditorCommand.AddMatrixRow)
        } finally {
            scene.close()
        }

        // Read-only mode must hide all canvas `+` pills cleanly.
        val readOnlyMatBounds = renderFormula(matSession, editable = false, onStructureAction = {})
        assertNull(readOnlyMatBounds["add_col:root#0"])
        assertNull(readOnlyMatBounds["add_row:root#0"])

        val sysSession = HeadlessEditorSession().apply { runScript("x = 1 sys2 y = 2") }
        val editSysBounds = renderFormula(sysSession, editable = true, onStructureAction = {})
        assertNotNull(editSysBounds["add_sys_row:root#0"])
        val roSysBounds = renderFormula(sysSession, editable = false, onStructureAction = {})
        assertNull(roSysBounds["add_sys_row:root#0"])
    }

    @Test
    fun blurredOptionalRootDegreeAndIntegralBoundsStayAbsentFromCaretMap() {
        val s = HeadlessEditorSession().apply { runScript("nroot -> x -> + int y") }
        val map = CaretMap()
        renderFormula(s, editable = true, caretMap = map)
        assertNull(map.slotBoundsFor(SlotPath().child(0, 0)), "Blurred empty Root.degree must not enter CaretMap")
        assertNotNull(map.slotBoundsFor(SlotPath().child(0, 1)), "Root.radicand must remain at fixed slot 1")
        assertNull(map.slotBoundsFor(SlotPath().child(2, 0)), "Indefinite Integral.lower must not enter CaretMap")
        assertNull(map.slotBoundsFor(SlotPath().child(2, 1)), "Indefinite Integral.upper must not enter CaretMap")
        assertNotNull(map.slotBoundsFor(SlotPath().child(2, 2)), "Integral.body must remain at fixed slot 2")
        assertFalse(map.allAnchors().any { it.path == SlotPath().child(0, 0) })
    }
}
