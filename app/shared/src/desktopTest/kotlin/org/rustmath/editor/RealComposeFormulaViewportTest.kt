package org.rustmath.editor

import androidx.compose.foundation.ScrollState
import androidx.compose.foundation.background
import androidx.compose.foundation.horizontalScroll
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.width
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
import androidx.compose.ui.unit.sp
import kotlinx.coroutines.ExperimentalCoroutinesApi
import kotlinx.coroutines.runBlocking
import kotlinx.coroutines.test.StandardTestDispatcher
import kotlinx.coroutines.test.TestCoroutineScheduler
import org.rustmath.editor.engine.EditorCommand
import org.rustmath.editor.engine.MathEditorEngine
import org.rustmath.editor.headless.HeadlessEditorSession
import org.rustmath.editor.model.Cursor
import org.rustmath.editor.model.RowNode
import org.rustmath.editor.model.Selection
import org.rustmath.editor.model.SlotPath
import org.rustmath.ui.math.CaretMap
import org.rustmath.ui.math.FormulaViewport
import org.rustmath.ui.math.MathFormulaView
import org.rustmath.ui.theme.RustMathTheme
import org.rustmath.ui.theme.ThemeMode
import kotlin.math.abs
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

/**
 * Real Compose pointer-routing, scroll-invariance, auto-scroll, and live AST mutation tests
 * for [FormulaViewport] and [MathFormulaView].
 */
class RealComposeFormulaViewportTest {
    private val longFormulaScript = "1 + 2 + 3 + 4 + 5 + 6 + 7 + 8 + 9 + 10 + 11 + 12 + 13 + 14 + 15"

    @Test
    fun scrolledViewportKeepsUnclippedCaretMapUnchangedAndRoutesScrolledTap() {
        val s = HeadlessEditorSession().apply { runScript(longFormulaScript) }
        val scrollState = ScrollState(initial = 0)
        val caretMap = CaretMap()
        val taps = mutableListOf<Cursor>()

        val scene = ImageComposeScene(width = 400, height = 160, density = Density(2f)) {
            RustMathTheme(themeMode = ThemeMode.LIGHT) {
                Box(Modifier.width(200.dp).background(Color.White)) {
                    FormulaViewport(
                        root = s.state.root,
                        cursor = Cursor(SlotPath(), 0),
                        selection = Selection.collapsed(SlotPath(), 0),
                        highlightEmptySlots = false,
                        onTapSlot = { p, i -> taps.add(Cursor(p, i)) },
                        onDoubleTapSlot = { _, _ -> },
                        onLongPressNode = { _, _ -> },
                        scrollState = scrollState,
                        caretMap = caretMap,
                    )
                }
            }
        }
        try {
            for (t in 0..8) scene.render(nanoTime = t * 50_000_000L)
            val unscrolled = caretMap.allAnchors().associateBy { Cursor(it.path, it.index) }
            assertTrue(scrollState.maxValue > 50, "Expected overflow, maxValue=${scrollState.maxValue}")

            runBlocking { scrollState.scrollTo(scrollState.maxValue) }
            scene.render(nanoTime = 500_000_000L)
            val scrolled = caretMap.allAnchors().associateBy { Cursor(it.path, it.index) }
            assertEquals(unscrolled.keys, scrolled.keys)
            for ((cursor, before) in unscrolled) {
                val after = assertNotNull(scrolled[cursor])
                assertTrue(before.matchesApprox(after, eps = 0.5f), "Drifted on scroll: $cursor")
            }

            // Tap the visible end anchor after scrolling all the way right.
            val target = Cursor(SlotPath(), s.state.root.size - 1)
            val anchor = assertNotNull(caretMap.anchorFor(target))
            val scenePos = Offset(8f + anchor.x - scrollState.value, 16f + anchor.midY)
            scene.sendPointerEvent(PointerEventType.Press, position = scenePos, timeMillis = 600L)
            scene.sendPointerEvent(PointerEventType.Release, position = scenePos, timeMillis = 620L)
            scene.render(nanoTime = 650_000_000L)
            assertEquals(listOf(target), taps)
        } finally {
            scene.close()
        }
    }

    @Test
    fun scrolledInspectBoundsStayUnclipped() {
        val s = HeadlessEditorSession().apply { runScript(longFormulaScript) }
        val inspectScroll = ScrollState(initial = 0)
        val inspected = linkedMapOf<String, Rect>()
        val scene = ImageComposeScene(width = 300, height = 160, density = Density(2f)) {
            RustMathTheme(themeMode = ThemeMode.LIGHT) {
                Box(Modifier.width(150.dp).horizontalScroll(inspectScroll)) {
                    MathFormulaView(
                        root = s.state.root,
                        editable = false,
                        onInspectBounds = { tag, rect -> inspected[tag] = rect },
                    )
                }
            }
        }
        try {
            scene.render(nanoTime = 0L)
            val widthBefore = assertNotNull(inspected["slot:root"]).width
            runBlocking { inspectScroll.scrollTo(inspectScroll.maxValue) }
            scene.render(nanoTime = 50_000_000L)
            val widthAfter = assertNotNull(inspected["slot:root"]).width
            assertTrue(abs(widthBefore - widthAfter) <= 0.5f, "Clipped on scroll: $widthBefore vs $widthAfter")
        } finally {
            scene.close()
        }
    }

    @OptIn(ExperimentalCoroutinesApi::class)
    @Test
    fun longPressInsideFormulaViewportPreservesSelectionAfterRelease() {
        val s = HeadlessEditorSession().apply { runScript("x + 2 * y") }
        var editorState by mutableStateOf(s.state)
        val caretMap = CaretMap()
        val scheduler = TestCoroutineScheduler()
        val dispatcher = StandardTestDispatcher(scheduler)
        val scene = ImageComposeScene(width = 600, height = 200, density = Density(2f), coroutineContext = dispatcher) {
            RustMathTheme(themeMode = ThemeMode.LIGHT) {
                FormulaViewport(
                    root = editorState.root,
                    cursor = editorState.cursor,
                    selection = editorState.selection,
                    highlightEmptySlots = false,
                    onTapSlot = { p, i -> editorState = MathEditorEngine.reduce(editorState, EditorCommand.TapSlot(p, i)) },
                    onDoubleTapSlot = { _, _ -> editorState = MathEditorEngine.reduce(editorState, EditorCommand.ExpandSelection) },
                    onLongPressNode = { _, _ -> editorState = MathEditorEngine.reduce(editorState, EditorCommand.ExpandSelection) },
                    caretMap = caretMap,
                )
            }
        }
        try {
            scene.render(nanoTime = 0L)
            scheduler.runCurrent()
            val anchor = assertNotNull(caretMap.anchorFor(Cursor(SlotPath(), 2)))
            val slotRect = assertNotNull(caretMap.slotBoundsFor(SlotPath())).rect
            val pos = Offset(8f + anchor.x, 16f + (anchor.midY - slotRect.top))

            scene.sendPointerEvent(PointerEventType.Press, position = pos, timeMillis = 100L)
            scheduler.advanceTimeBy(700L)
            scheduler.runCurrent()
            scene.render(nanoTime = 800_000_000L)
            assertTrue(editorState.hasSelection, "Expected long-press to expand selection")
            val selectedRange = editorState.selection

            scene.sendPointerEvent(PointerEventType.Release, position = pos, timeMillis = 850L)
            scheduler.runCurrent()
            scene.render(nanoTime = 900_000_000L)
            assertEquals(selectedRange, editorState.selection)
        } finally {
            scene.close()
        }
    }

    @Test
    fun blankViewportTapAndHorizontalDragBehaveCleanly() {
        val shortSession = HeadlessEditorSession().apply { runScript("x + 1") }
        val taps = mutableListOf<Cursor>()
        val scene = ImageComposeScene(width = 700, height = 180, density = Density(2f)) {
            RustMathTheme(themeMode = ThemeMode.LIGHT) {
                Box(Modifier.width(350.dp).background(Color.White)) {
                    FormulaViewport(
                        root = shortSession.state.root,
                        cursor = shortSession.state.cursor,
                        selection = shortSession.state.selection,
                        highlightEmptySlots = false,
                        onTapSlot = { p, i -> taps.add(Cursor(p, i)) },
                        onDoubleTapSlot = { _, _ -> },
                        onLongPressNode = { _, _ -> },
                    )
                }
            }
        }
        try {
            scene.render(nanoTime = 0L)
            val blankRight = Offset(620f, 40f)
            scene.sendPointerEvent(PointerEventType.Press, position = blankRight, timeMillis = 100L)
            scene.sendPointerEvent(PointerEventType.Release, position = blankRight, timeMillis = 120L)
            scene.render(nanoTime = 150_000_000L)
            assertEquals(listOf(Cursor(SlotPath(), shortSession.state.root.size)), taps)
        } finally {
            scene.close()
        }

        // Horizontal drag across overflowing viewport must scroll without triggering a tap.
        val longSession = HeadlessEditorSession().apply { runScript(longFormulaScript) }
        val dragScroll = ScrollState(initial = 0)
        val dragTaps = mutableListOf<Cursor>()
        val dragScene = ImageComposeScene(width = 400, height = 160, density = Density(2f)) {
            RustMathTheme(themeMode = ThemeMode.LIGHT) {
                Box(Modifier.width(200.dp).background(Color.White)) {
                    FormulaViewport(
                        root = longSession.state.root,
                        cursor = Cursor(SlotPath(), 0),
                        selection = Selection.collapsed(SlotPath(), 0),
                        highlightEmptySlots = false,
                        onTapSlot = { p, i -> dragTaps.add(Cursor(p, i)) },
                        onDoubleTapSlot = { _, _ -> },
                        onLongPressNode = { _, _ -> },
                        scrollState = dragScroll,
                    )
                }
            }
        }
        try {
            for (t in 0..8) dragScene.render(nanoTime = t * 50_000_000L)
            dragScene.sendPointerEvent(PointerEventType.Press, position = Offset(300f, 40f), type = PointerType.Touch, timeMillis = 500L)
            dragScene.sendPointerEvent(PointerEventType.Move, position = Offset(220f, 40f), type = PointerType.Touch, timeMillis = 540L)
            dragScene.sendPointerEvent(PointerEventType.Move, position = Offset(120f, 40f), type = PointerType.Touch, timeMillis = 580L)
            dragScene.sendPointerEvent(PointerEventType.Release, position = Offset(120f, 40f), type = PointerType.Touch, timeMillis = 600L)
            dragScene.render(nanoTime = 650_000_000L)
            assertTrue(dragScroll.value > 0, "Expected drag to scroll viewport")
            assertTrue(dragTaps.isEmpty(), "Drag must not fire tap: $dragTaps")
        } finally {
            dragScene.close()
        }
    }

    @Test
    fun caretAutoScrollFollowsCursorToEndAndBackAcrossRapidSteps() {
        val s = HeadlessEditorSession().apply { runScript(longFormulaScript) }
        val endIndex = s.state.root.size
        var cursor by mutableStateOf(Cursor(SlotPath(), 0))
        val scrollState = ScrollState(initial = 0)
        val scene = ImageComposeScene(width = 400, height = 160, density = Density(2f)) {
            RustMathTheme(themeMode = ThemeMode.LIGHT) {
                Box(Modifier.width(200.dp).background(Color.White)) {
                    FormulaViewport(
                        root = s.state.root,
                        cursor = cursor,
                        selection = Selection.collapsed(cursor.path, cursor.index),
                        highlightEmptySlots = false,
                        onTapSlot = { _, _ -> },
                        onDoubleTapSlot = { _, _ -> },
                        onLongPressNode = { _, _ -> },
                        scrollState = scrollState,
                    )
                }
            }
        }
        try {
            for (t in 0..8) scene.render(nanoTime = t * 50_000_000L)
            cursor = Cursor(SlotPath(), endIndex)
            for (t in 9..25) scene.render(nanoTime = t * 50_000_000L)
            assertTrue(scrollState.value > 0, "Expected auto-scroll right for end cursor")

            cursor = Cursor(SlotPath(), endIndex / 2)
            scene.render(nanoTime = 26 * 50_000_000L)
            cursor = Cursor(SlotPath(), 0)
            for (t in 27..45) scene.render(nanoTime = t * 50_000_000L)
            assertEquals(0, scrollState.value, "Expected auto-scroll back to 0 after rapid move")
        } finally {
            scene.close()
        }
    }

    @Test
    fun realPointerEventsAndLiveAstReplacementWorkCleanly() {
        val s1 = HeadlessEditorSession().apply { runScript("x ^ 2 -> + a /") }
        val s2 = HeadlessEditorSession().apply { runScript("x") }
        var currentRoot: RowNode by mutableStateOf(s1.state.root)
        // Root children: [x(0), Sup(2)(1), +(2), Frac(a, □)(3)]
        var currentSel: Selection by mutableStateOf(Selection.collapsed(SlotPath().child(3, 1), 0))
        val caretMap = CaretMap()
        val taps = mutableListOf<Cursor>()
        val doubleTaps = mutableListOf<Cursor>()
        val padPx = 48f

        val scene = ImageComposeScene(width = 760, height = 360, density = Density(2f)) {
            RustMathTheme(themeMode = ThemeMode.LIGHT) {
                Box(Modifier.background(Color.White).padding(24.dp)) {
                    MathFormulaView(
                        root = currentRoot,
                        baseFontSize = 28.sp,
                        editable = true,
                        selection = currentSel,
                        caretMap = caretMap,
                        onTapSlot = { p, i -> taps.add(Cursor(p, i)) },
                        onDoubleTapSlot = { p, i -> doubleTaps.add(Cursor(p, i)) },
                    )
                }
            }
        }
        try {
            scene.render(nanoTime = 0L)
            val targets = listOf(Cursor(SlotPath(), 0), Cursor(SlotPath(), 1), Cursor(SlotPath().child(1, 0), 1))
            var tMs = 1_000L
            for (target in targets) {
                val anchor = assertNotNull(caretMap.anchorFor(target))
                val pos = Offset(padPx + anchor.x, padPx + anchor.midY)
                scene.sendPointerEvent(PointerEventType.Press, position = pos, timeMillis = tMs)
                scene.sendPointerEvent(PointerEventType.Release, position = pos, timeMillis = tMs + 20L)
                scene.render(nanoTime = (tMs + 40L) * 1_000_000L)
                tMs += 600L
            }
            assertEquals(targets, taps)

            val expAnchor = assertNotNull(caretMap.anchorFor(targets.last()))
            val expPos = Offset(padPx + expAnchor.x, padPx + expAnchor.midY)
            scene.sendPointerEvent(PointerEventType.Press, position = expPos, timeMillis = tMs)
            scene.sendPointerEvent(PointerEventType.Release, position = expPos, timeMillis = tMs + 20L)
            scene.sendPointerEvent(PointerEventType.Press, position = expPos, timeMillis = tMs + 100L)
            scene.sendPointerEvent(PointerEventType.Release, position = expPos, timeMillis = tMs + 120L)
            scene.render(nanoTime = (tMs + 140L) * 1_000_000L)
            assertEquals(listOf(targets.last()), doubleTaps)

            currentRoot = s2.state.root
            currentSel = Selection.collapsed(SlotPath(), 1)
            Snapshot.sendApplyNotifications()
            scene.render(nanoTime = (tMs + 200L) * 1_000_000L)
            assertNull(caretMap.slotBoundsFor(SlotPath().child(3, 1)))
            assertEquals(setOf(Cursor(SlotPath(), 0), Cursor(SlotPath(), 1)), caretMap.allAnchors().map { Cursor(it.path, it.index) }.toSet())
        } finally {
            scene.close()
        }
    }
}
