package org.rustmath.editor

import androidx.compose.foundation.background
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.padding
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.setValue
import androidx.compose.runtime.snapshots.Snapshot
import androidx.compose.ui.ImageComposeScene
import androidx.compose.ui.Modifier
import androidx.compose.ui.geometry.Offset
import androidx.compose.ui.geometry.Rect
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.input.pointer.PointerEventType
import androidx.compose.ui.input.pointer.PointerType
import androidx.compose.ui.unit.Density
import androidx.compose.ui.unit.dp
import org.rustmath.editor.engine.EditorCommand
import org.rustmath.editor.headless.HeadlessEditorSession
import org.rustmath.editor.model.Cursor
import org.rustmath.editor.model.SlotPath
import org.rustmath.model.LocaleDto
import org.rustmath.ui.i18n.uiStringsFor
import org.rustmath.ui.math.CaretMap
import org.rustmath.ui.math.FormulaViewport
import org.rustmath.ui.theme.RustMathTheme
import org.rustmath.ui.theme.ThemeMode
import kotlin.math.abs
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

/**
 * Real Compose + Skia verification of Phase 6 canvas UX:
 * - Floating selection action bar (`Cut | Copy | Delete` + contextual `Root degree` / `Limits`)
 *   causes literal 0.0px vertical layout shift on the formula.
 * - Direct desktop mouse drag-select across [CaretMap] produces balanced selections.
 * - Mouse/touch drag of an active selection onto another [CaretMap] anchor dispatches `MoveRange`.
 */
class RealComposePhase6SelectionTest {
    @Test
    fun floatingSelectionBarCausesZeroLayoutShiftAndDispatchesContextualVerbs() {
        val session = HeadlessEditorSession().apply { runScript("sqrt x + 1") }
        var state by mutableStateOf(session.state)
        val caretMap = CaretMap()
        val bounds = linkedMapOf<String, Rect>()

        val scene = ImageComposeScene(width = 760, height = 340, density = Density(2f)) {
            RustMathTheme(themeMode = ThemeMode.LIGHT) {
                Box(Modifier.background(Color.White).padding(16.dp)) {
                    FormulaViewport(
                        root = state.root,
                        cursor = state.cursor,
                        selection = state.selection,
                        highlightEmptySlots = false,
                        locale = LocaleDto.RU,
                        capabilities = session.capabilities(),
                        strings = uiStringsFor(LocaleDto.RU),
                        caretMap = caretMap,
                        onTapSlot = { p, i ->
                            session.dispatch(EditorCommand.TapSlot(p, i))
                            state = session.state
                        },
                        onDoubleTapSlot = { _, _ ->
                            session.dispatch(EditorCommand.ExpandSelection)
                            state = session.state
                        },
                        onLongPressNode = { _, _ ->
                            session.dispatch(EditorCommand.ExpandSelection)
                            state = session.state
                        },
                        onBalancedSelect = { a, f ->
                            session.dispatch(EditorCommand.SetBalancedSelection(a, f))
                            state = session.state
                        },
                        onMoveRange = { from, to ->
                            session.dispatch(EditorCommand.MoveRange(from, to))
                            state = session.state
                        },
                        onStructureAction = { cmd ->
                            session.dispatch(cmd)
                            state = session.state
                        },
                        onInspectBounds = { tag, rect -> bounds[tag] = rect },
                    )
                }
            }
        }
        try {
            scene.render(nanoTime = 0L)
            assertNull(bounds["sel_bar"], "Floating toolbar must be hidden when no selection is active")
            val xKey = assertNotNull(bounds.keys.firstOrNull { it.startsWith("tok:") && it.endsWith(":x") }, "Missing radicand x token before selection: ${bounds.keys}")
            val tokBefore = bounds.getValue(xKey)

            // Select the whole `Root` node -> floating toolbar appears with `Root degree` verb and 0.0px formula shift!
            session.runScript("select_slot select_slot")
            state = session.state
            Snapshot.sendApplyNotifications()
            scene.render(nanoTime = 100_000_000L)

            val tokAfter = assertNotNull(bounds[xKey])
            assertTrue(
                abs(tokBefore.top - tokAfter.top) <= 0.5f,
                "Floating bar shifted formula vertically: before=${tokBefore.top} vs after=${tokAfter.top}",
            )
            assertNotNull(bounds["sel_bar:cut"])
            assertNotNull(bounds["sel_bar:copy"])
            assertNotNull(bounds["sel_bar:delete"])
            val rootVerb = assertNotNull(bounds["sel_bar:root_degree"], "Expected 'Root degree' verb on selected Root")
            assertNull(bounds["sel_bar:integral_limits"], "Integral limits verb must not appear on Root")

            // Click `Root degree` verb -> opens Root.degree slot immediately!
            scene.sendPointerEvent(PointerEventType.Press, position = rootVerb.center, timeMillis = 200L)
            scene.sendPointerEvent(PointerEventType.Release, position = rootVerb.center, timeMillis = 220L)
            scene.render(nanoTime = 240_000_000L)
            assertEquals(Cursor(SlotPath().child(0, 0), 0), session.state.cursor)

            // Type `3` -> `∛(x+1)`!
            session.runScript("3")
            assertEquals("{root({3},{x+1})}", session.toProtocol())
        } finally {
            scene.close()
        }
    }

    @Test
    fun integralSelectionExposesLimitsVerbAndDesktopMouseDragsSelectAndMoveRange() {
        val intSession = HeadlessEditorSession().apply { runScript("int x select_slot select_slot") }
        val intBounds = linkedMapOf<String, Rect>()
        val intScene = ImageComposeScene(width = 760, height = 340, density = Density(2f)) {
            RustMathTheme(themeMode = ThemeMode.LIGHT) {
                Box(Modifier.background(Color.White).padding(16.dp)) {
                    FormulaViewport(
                        root = intSession.state.root,
                        cursor = intSession.state.cursor,
                        selection = intSession.state.selection,
                        highlightEmptySlots = false,
                        locale = LocaleDto.EN,
                        capabilities = intSession.capabilities(),
                        strings = uiStringsFor(LocaleDto.EN),
                        onTapSlot = { _, _ -> },
                        onDoubleTapSlot = { _, _ -> },
                        onLongPressNode = { _, _ -> },
                        onStructureAction = { intSession.dispatch(it) },
                        onInspectBounds = { tag, rect -> intBounds[tag] = rect },
                    )
                }
            }
        }
        try {
            intScene.render(nanoTime = 0L)
            assertNotNull(intBounds["sel_bar:integral_limits"], "Expected 'Limits' verb on selected IntegralNode")
            assertNull(intBounds["sel_bar:root_degree"])
        } finally {
            intScene.close()
        }

        // Desktop mouse drag-select + mouse MoveRange drag-and-drop: `1 + x/2` -> `(1+x)/2`!
        val dragSession = HeadlessEditorSession().apply { runScript("1 + x / 2") }
        var dragState by mutableStateOf(dragSession.state)
        val dragMap = CaretMap()
        val dragBounds = linkedMapOf<String, Rect>()
        val dragScene = ImageComposeScene(width = 760, height = 340, density = Density(2f)) {
            RustMathTheme(themeMode = ThemeMode.LIGHT) {
                Box(Modifier.background(Color.White).padding(16.dp)) {
                    FormulaViewport(
                        root = dragState.root,
                        cursor = dragState.cursor,
                        selection = dragState.selection,
                        highlightEmptySlots = false,
                        locale = LocaleDto.RU,
                        capabilities = dragSession.capabilities(),
                        strings = uiStringsFor(LocaleDto.RU),
                        caretMap = dragMap,
                        onTapSlot = { p, i ->
                            dragSession.dispatch(EditorCommand.TapSlot(p, i))
                            dragState = dragSession.state
                        },
                        onDoubleTapSlot = { _, _ -> },
                        onLongPressNode = { _, _ -> },
                        onBalancedSelect = { a, f ->
                            dragSession.dispatch(EditorCommand.SetBalancedSelection(a, f))
                            dragState = dragSession.state
                        },
                        onMoveRange = { from, to ->
                            dragSession.dispatch(EditorCommand.MoveRange(from, to))
                            dragState = dragSession.state
                        },
                        onStructureAction = {
                            dragSession.dispatch(it)
                            dragState = dragSession.state
                        },
                        onInspectBounds = { tag, rect -> dragBounds[tag] = rect },
                    )
                }
            }
        }
        try {
            dragScene.render(nanoTime = 0L)
            val rootSlot = assertNotNull(dragBounds["slot:root"])
            val a0 = assertNotNull(dragMap.anchorFor(Cursor(SlotPath(), 0)))
            val a2 = assertNotNull(dragMap.anchorFor(Cursor(SlotPath(), 2)))
            val num0 = assertNotNull(dragMap.anchorFor(Cursor(SlotPath().child(2, 0), 0)))
            val originX = rootSlot.left - a0.x
            val originY = rootSlot.top

            // 1. Mouse press at index 0 and drag past touchSlop to index 2 -> selects `1+`!
            val p0 = Offset(originX + a0.x, originY + a0.midY)
            val p2 = Offset(originX + a2.x, originY + a2.midY)
            dragScene.sendPointerEvent(PointerEventType.Press, position = p0, type = PointerType.Mouse, timeMillis = 100L)
            dragScene.sendPointerEvent(PointerEventType.Move, position = p2, type = PointerType.Mouse, timeMillis = 140L)
            dragScene.sendPointerEvent(PointerEventType.Release, position = p2, type = PointerType.Mouse, timeMillis = 160L)
            Snapshot.sendApplyNotifications()
            dragScene.render(nanoTime = 180_000_000L)
            assertEquals("[1+]Frac(x, 2)", dragSession.toDebugTree())

            // 2. Mouse press inside selected `[1+]` and drag onto `Frac.num[0]` -> moves `1+` into numerator!
            val midSel = Offset((p0.x + p2.x) * 0.5f, (p0.y + p2.y) * 0.5f)
            val dropTarget = Offset(originX + num0.x, originY + num0.midY)
            dragScene.sendPointerEvent(PointerEventType.Press, position = midSel, type = PointerType.Mouse, timeMillis = 300L)
            dragScene.sendPointerEvent(PointerEventType.Move, position = dropTarget, type = PointerType.Mouse, timeMillis = 350L)
            dragScene.sendPointerEvent(PointerEventType.Release, position = dropTarget, type = PointerType.Mouse, timeMillis = 380L)
            Snapshot.sendApplyNotifications()
            dragScene.render(nanoTime = 400_000_000L)
            assertEquals("{frac({1+x},{2})}", dragSession.toProtocol())
        } finally {
            dragScene.close()
        }
    }
}
