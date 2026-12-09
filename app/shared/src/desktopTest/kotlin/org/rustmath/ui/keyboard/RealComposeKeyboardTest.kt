package org.rustmath.ui.keyboard

import androidx.compose.foundation.background
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.setValue
import androidx.compose.ui.ImageComposeScene
import androidx.compose.ui.Modifier
import androidx.compose.ui.geometry.Offset
import androidx.compose.ui.geometry.Rect
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.input.pointer.PointerEventType
import androidx.compose.ui.input.pointer.PointerType
import androidx.compose.ui.layout.onGloballyPositioned
import androidx.compose.ui.unit.Density
import androidx.compose.ui.unit.IntSize
import kotlinx.coroutines.ExperimentalCoroutinesApi
import kotlinx.coroutines.test.StandardTestDispatcher
import kotlinx.coroutines.test.TestCoroutineScheduler
import org.rustmath.bridge.NativeSolverClient
import org.rustmath.editor.engine.EditorCommand
import org.rustmath.editor.headless.HeadlessEditorSession
import org.rustmath.editor.headless.KeyboardTab
import org.rustmath.editor.model.ContextCapabilities
import org.rustmath.editor.model.IncompleteReason
import org.rustmath.editor.model.InputValidation
import org.rustmath.editor.model.SlotPath
import org.rustmath.model.LocaleDto
import org.rustmath.model.SolveRequest
import org.rustmath.ui.i18n.uiStringsFor
import org.rustmath.ui.theme.RustMathTheme
import org.rustmath.ui.theme.ThemeMode
import java.io.File
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

/**
 * Real Compose + Skia rendering, measured-coordinate gesture, and real Rust bridge tests
 * for the redesigned 3-sheet [MathKeyboard].
 */
class RealComposeKeyboardTest {
    private val defaultCaps = ContextCapabilities(
        canExpandSelection = false,
        canShrinkSelection = false,
        hasSelection = false,
        canSlurpRight = false,
        canUnwrap = false,
        canConvertSqrtToNthRoot = false,
        canConvertNthRootToSqrt = false,
        canSwapFraction = false,
        insideSystem = false,
        canRemoveSystemRow = false,
        canCutOrCopy = false,
        canPaste = false,
        canUndo = true,
        canRedo = false,
    )

    private fun measureKeyboardSize(
        widthPx: Int,
        tab: KeyboardTab,
        validation: InputValidation = InputValidation.Empty,
        hasSelection: Boolean = false,
        locale: LocaleDto = LocaleDto.RU,
    ): IntSize {
        var measured = IntSize.Zero
        val scene = ImageComposeScene(width = widthPx, height = 900, density = Density(2f)) {
            RustMathTheme(themeMode = ThemeMode.LIGHT) {
                Box(Modifier.fillMaxWidth().background(Color.White)) {
                    MathKeyboard(
                        activeTab = tab,
                        locale = locale,
                        validation = validation,
                        capabilities = defaultCaps.copy(hasSelection = hasSelection),
                        isFormulaEmpty = false,
                        strings = uiStringsFor(locale),
                        onSelectTab = {},
                        onCommand = {},
                        onJumpEmptySlot = {},
                        onEnterAction = {},
                        modifier = Modifier.onGloballyPositioned { measured = it.size },
                    )
                }
            }
        }
        try {
            val image = scene.render(nanoTime = 0L)
            if (widthPx == 780 && !hasSelection && tab == KeyboardTab.FUNCTIONS) {
                (System.getProperty("rustmath.gallery.outDir") ?: System.getenv("RUSTMATH_GALLERY_OUT_DIR"))
                    ?.takeIf { it.isNotBlank() }
                    ?.let { File(it).apply { mkdirs() } }
                    ?.let { dir ->
                        image.encodeToData()?.bytes?.let { File(dir, "keyboard_functions_ru.png").writeBytes(it) }
                    }
            }
        } finally {
            scene.close()
        }
        return measured
    }

    @Test
    fun keyboardHeightIsStrictlyIdenticalAcrossAllSheetsStatesAndWidths() {
        for (widthPx in listOf(640, 780)) { // 320.dp narrow phone and 390.dp standard phone @ 2x density
            val hMain = measureKeyboardSize(widthPx, KeyboardTab.MAIN, InputValidation.Empty, hasSelection = false).height
            val hFn = measureKeyboardSize(widthPx, KeyboardTab.FUNCTIONS, InputValidation.Ready("{x}"), hasSelection = false).height
            val hAbc = measureKeyboardSize(
                widthPx,
                KeyboardTab.ABC,
                InputValidation.Incomplete(SlotPath(), IncompleteReason.EMPTY_SLOT),
                hasSelection = true,
            ).height
            val hMainSel = measureKeyboardSize(widthPx, KeyboardTab.MAIN, InputValidation.Ready("{x+1}"), hasSelection = true).height

            assertTrue(hMain > 400, "Expected realistic keyboard height at width=$widthPx, got $hMain px")
            assertEquals(hMain, hFn, "Height jumped between 123 and f at width=$widthPx")
            assertEquals(hMain, hAbc, "Height jumped between 123 and abc at width=$widthPx")
            assertEquals(hMain, hMainSel, "Height jumped on selection at width=$widthPx")
        }
    }

    @OptIn(ExperimentalCoroutinesApi::class)
    @Test
    fun measuredKeyCoordinatesDriveGapTapFlickUpAndSlidePopup() {
        val commands = mutableListOf<EditorCommand>()
        val keyBounds = linkedMapOf<String, Rect>()
        val scheduler = TestCoroutineScheduler()
        val dispatcher = StandardTestDispatcher(scheduler)

        val scene = ImageComposeScene(width = 780, height = 900, density = Density(2f), coroutineContext = dispatcher) {
            RustMathTheme(themeMode = ThemeMode.LIGHT) {
                MathKeyboard(
                    activeTab = KeyboardTab.MAIN,
                    locale = LocaleDto.EN,
                    validation = InputValidation.Empty,
                    capabilities = defaultCaps,
                    isFormulaEmpty = true,
                    strings = uiStringsFor(LocaleDto.EN),
                    onSelectTab = {},
                    onCommand = { commands.add(it) },
                    onJumpEmptySlot = {},
                    onEnterAction = {},
                    onInspectKeyBounds = { tag, rect -> keyBounds[tag] = rect },
                )
            }
        }
        try {
            scene.render(nanoTime = 0L)
            scheduler.runCurrent()

            val r7 = assertNotNull(keyBounds["DIGIT_7"], "Missing DIGIT_7 bounds")
            val r8 = assertNotNull(keyBounds["DIGIT_8"], "Missing DIGIT_8 bounds")
            val rSq = assertNotNull(keyBounds["SQUARE"], "Missing SQUARE bounds")
            val rPow = assertNotNull(keyBounds["POWER"], "Missing POWER bounds")
            val rFrac = assertNotNull(keyBounds["FRACTION"], "Missing FRACTION bounds")
            val rX = assertNotNull(keyBounds["VAR_X"], "Missing VAR_X bounds")
            assertTrue(r8.left > r7.right, "Expected real visual gap between 7 and 8")

            val galleryDir = (System.getProperty("rustmath.gallery.outDir")
                ?: System.getenv("RUSTMATH_GALLERY_OUT_DIR"))
                ?.takeIf { it.isNotBlank() }
                ?.let { File(it).apply { mkdirs() } }
            galleryDir?.let { dir ->
                scene.render(nanoTime = 1_000_000L).encodeToData()?.bytes?.let { File(dir, "keyboard_main_en.png").writeBytes(it) }
            }

            // 1. Tap strictly inside the visual gap between `7` and `8` -> zero dead zones!
            val gapPoint = Offset((r7.right + r8.left) * 0.5f, r7.center.y)
            scene.sendPointerEvent(PointerEventType.Press, position = gapPoint, type = PointerType.Touch, timeMillis = 100L)
            scene.sendPointerEvent(PointerEventType.Release, position = gapPoint, type = PointerType.Touch, timeMillis = 120L)
            scene.render(nanoTime = 140_000_000L)
            assertEquals(1, commands.size)
            assertTrue(commands.last() is EditorCommand.InsertDigit)
            commands.clear()

            // 2. Flick-up from real center of `□²` (`↑□³`) -> InsertCube!
            scene.sendPointerEvent(PointerEventType.Press, position = rSq.center, type = PointerType.Touch, timeMillis = 200L)
            scene.sendPointerEvent(PointerEventType.Move, position = rSq.center + Offset(0f, -56f), type = PointerType.Touch, timeMillis = 240L)
            scene.sendPointerEvent(PointerEventType.Release, position = rSq.center + Offset(0f, -56f), type = PointerType.Touch, timeMillis = 260L)
            scene.render(nanoTime = 280_000_000L)
            assertEquals(listOf<EditorCommand>(EditorCommand.InsertCube), commands)
            commands.clear()

            // 2b. Long-press `□²` -> popup with `□³` -> InsertCube!
            scene.sendPointerEvent(PointerEventType.Press, position = rSq.center, type = PointerType.Touch, timeMillis = 300L)
            scheduler.advanceTimeBy(340L)
            scheduler.runCurrent()
            val sqPopupImg = scene.render(nanoTime = 640_000_000L)
            galleryDir?.let { dir ->
                sqPopupImg.encodeToData()?.bytes?.let { File(dir, "keyboard_square_popup.png").writeBytes(it) }
            }
            scene.sendPointerEvent(PointerEventType.Release, position = rSq.center, type = PointerType.Touch, timeMillis = 660L)
            scene.render(nanoTime = 680_000_000L)
            assertEquals(listOf<EditorCommand>(EditorCommand.InsertCube), commands)
            commands.clear()

            // 2c. Long-press `□ⁿ` -> popup with `□⁻¹` -> InsertReciprocal!
            scene.sendPointerEvent(PointerEventType.Press, position = rPow.center, type = PointerType.Touch, timeMillis = 700L)
            scheduler.advanceTimeBy(340L)
            scheduler.runCurrent()
            scene.render(nanoTime = 1_040_000_000L)
            scene.sendPointerEvent(PointerEventType.Release, position = rPow.center, type = PointerType.Touch, timeMillis = 1_060L)
            scene.render(nanoTime = 1_080_000_000L)
            assertEquals(listOf<EditorCommand>(EditorCommand.InsertReciprocal), commands)
            commands.clear()

            // 2d. Long-press fraction key -> vertical mixed fraction icon popup -> InsertMixedFraction!
            scene.sendPointerEvent(PointerEventType.Press, position = rFrac.center, type = PointerType.Touch, timeMillis = 1_100L)
            scheduler.advanceTimeBy(340L)
            scheduler.runCurrent()
            val fracPopupImg = scene.render(nanoTime = 1_440_000_000L)
            galleryDir?.let { dir ->
                fracPopupImg.encodeToData()?.bytes?.let { File(dir, "keyboard_frac_popup.png").writeBytes(it) }
            }
            val mixedPos = Offset(rFrac.left - 36f, rFrac.center.y)
            scene.sendPointerEvent(PointerEventType.Move, position = mixedPos, type = PointerType.Touch, timeMillis = 1_460L)
            scene.sendPointerEvent(PointerEventType.Release, position = mixedPos, type = PointerType.Touch, timeMillis = 1_480L)
            scene.render(nanoTime = 1_500_000_000L)
            assertEquals(listOf<EditorCommand>(EditorCommand.InsertMixedFraction), commands)
            commands.clear()

            // 3. Hold real center of `x`, wait for slide popup, slide right to `z` (index 1), release -> InsertVariable("z")!
            scene.sendPointerEvent(PointerEventType.Press, position = rX.center, type = PointerType.Touch, timeMillis = 1_600L)
            scheduler.advanceTimeBy(340L)
            scheduler.runCurrent()
            scene.render(nanoTime = 1_950_000_000L)
            val slidePos = Offset(rX.left + 148f, rX.center.y)
            scene.sendPointerEvent(PointerEventType.Move, position = slidePos, type = PointerType.Touch, timeMillis = 1_980L)
            scene.sendPointerEvent(PointerEventType.Release, position = slidePos, type = PointerType.Touch, timeMillis = 2_000L)
            scene.render(nanoTime = 2_020_000_000L)
            assertEquals(listOf<EditorCommand>(EditorCommand.InsertVariable("z")), commands)
        } finally {
            scene.close()
        }
    }

    @Test
    fun trackpadDragEmitsHorizontalAndVerticalNavigation() {
        val commands = mutableListOf<EditorCommand>()
        val scene = ImageComposeScene(width = 780, height = 200, density = Density(2f)) {
            RustMathTheme(themeMode = ThemeMode.LIGHT) {
                CursorTrackpad(
                    contentDesc = "Trackpad",
                    onCommand = { commands.add(it) },
                    modifier = Modifier.fillMaxWidth(),
                )
            }
        }
        try {
            scene.render(nanoTime = 0L)
            scene.sendPointerEvent(PointerEventType.Press, position = Offset(200f, 50f), type = PointerType.Touch, timeMillis = 100L)
            scene.sendPointerEvent(PointerEventType.Move, position = Offset(260f, 50f), type = PointerType.Touch, timeMillis = 140L)
            scene.sendPointerEvent(PointerEventType.Move, position = Offset(260f, 0f), type = PointerType.Touch, timeMillis = 180L)
            scene.sendPointerEvent(PointerEventType.Release, position = Offset(260f, 0f), type = PointerType.Touch, timeMillis = 200L)
            scene.render(nanoTime = 220_000_000L)

            assertTrue(commands.contains(EditorCommand.MoveRight))
            assertTrue(commands.contains(EditorCommand.MoveUp))
        } finally {
            scene.close()
        }
    }

    @OptIn(ExperimentalCoroutinesApi::class)
    @Test
    fun backspaceRepeatsAndSheetAutoReturnAndDoubleTapLockUseRealBounds() {
        val commands = mutableListOf<EditorCommand>()
        val keyBounds = linkedMapOf<String, Rect>()
        val scheduler = TestCoroutineScheduler()
        val dispatcher = StandardTestDispatcher(scheduler)
        var tab by mutableStateOf(KeyboardTab.MAIN)

        val scene = ImageComposeScene(width = 780, height = 900, density = Density(2f), coroutineContext = dispatcher) {
            RustMathTheme(themeMode = ThemeMode.LIGHT) {
                MathKeyboard(
                    activeTab = tab,
                    locale = LocaleDto.EN,
                    validation = InputValidation.Empty,
                    capabilities = defaultCaps,
                    isFormulaEmpty = false,
                    strings = uiStringsFor(LocaleDto.EN),
                    onSelectTab = { tab = it },
                    onCommand = { commands.add(it) },
                    onJumpEmptySlot = {},
                    onEnterAction = {},
                    onInspectKeyBounds = { tag, rect -> keyBounds[tag] = rect },
                )
            }
        }
        try {
            scene.render(nanoTime = 0L)
            scheduler.runCurrent()

            val bsCenter = assertNotNull(keyBounds["BACKSPACE"]).center
            scene.sendPointerEvent(PointerEventType.Press, position = bsCenter, type = PointerType.Touch, timeMillis = 100L)
            scheduler.advanceTimeBy(700L)
            scheduler.runCurrent()
            scene.sendPointerEvent(PointerEventType.Release, position = bsCenter, type = PointerType.Touch, timeMillis = 800L)
            scene.render(nanoTime = 820_000_000L)
            assertTrue(commands.count { it == EditorCommand.Backspace } >= 4)

            val fnCenter = assertNotNull(keyBounds["SHEET_FUNCTIONS"]).center
            scene.sendPointerEvent(PointerEventType.Press, position = fnCenter, type = PointerType.Touch, timeMillis = 1000L)
            scene.sendPointerEvent(PointerEventType.Release, position = fnCenter, type = PointerType.Touch, timeMillis = 1020L)
            scene.render(nanoTime = 1_040_000_000L)
            assertEquals(KeyboardTab.FUNCTIONS, tab)

            val sinCenter = assertNotNull(keyBounds["SIN"]).center
            scene.sendPointerEvent(PointerEventType.Press, position = sinCenter, type = PointerType.Touch, timeMillis = 1100L)
            scene.sendPointerEvent(PointerEventType.Release, position = sinCenter, type = PointerType.Touch, timeMillis = 1120L)
            scene.render(nanoTime = 1_140_000_000L)
            assertEquals(EditorCommand.InsertFunction("sin", 1), commands.last())
            assertEquals(KeyboardTab.MAIN, tab, "Expected auto-return to MAIN")

            // Double-tap Pos 1 within 350ms -> locks FUNCTIONS.
            scene.sendPointerEvent(PointerEventType.Press, position = fnCenter, type = PointerType.Touch, timeMillis = 1500L)
            scene.sendPointerEvent(PointerEventType.Release, position = fnCenter, type = PointerType.Touch, timeMillis = 1520L)
            scene.render(nanoTime = 1_540_000_000L)
            scene.sendPointerEvent(PointerEventType.Press, position = fnCenter, type = PointerType.Touch, timeMillis = 1620L)
            scene.sendPointerEvent(PointerEventType.Release, position = fnCenter, type = PointerType.Touch, timeMillis = 1640L)
            scene.render(nanoTime = 1_660_000_000L)
            scene.sendPointerEvent(PointerEventType.Press, position = sinCenter, type = PointerType.Touch, timeMillis = 1700L)
            scene.sendPointerEvent(PointerEventType.Release, position = sinCenter, type = PointerType.Touch, timeMillis = 1720L)
            scene.render(nanoTime = 1_740_000_000L)
            assertEquals(KeyboardTab.FUNCTIONS, tab, "Locked FUNCTIONS sheet must stay open")
        } finally {
            scene.close()
        }
    }

    @Test
    fun allNewlyWiredFunctionKeysSerializeAndSolveInRealRustEngine() {
        val cases = listOf(
            "5 !" to "120",
            "choose 5 -> 2" to "10",
            "perm 5 -> 2" to "20",
            "sin 90 deg" to "1",
            "log2 8" to "3",
            "exp_e 0" to "1",
            "re 3 + 4 * i" to "3",
            "im 3 + 4 * i" to "4",
            "sigma 4 -> k" to "10",
            "nderiv x cube" to "6x",
            "det mat 1 next 2 next 3 next 4" to "-2",
            "a _ 1 + 2 = 5" to "3",
        )
        for ((script, expected) in cases) {
            val s = HeadlessEditorSession().apply { runScript(script) }
            val proto = s.toProtocol()
            val resp = NativeSolverClient.solve(SolveRequest(protocolInput = proto, locale = LocaleDto.EN))
            assertTrue(resp.ok, "Rust bridge failed for script='$script' proto='$proto': ${resp.error}")
            assertTrue(
                resp.answer.contains(expected),
                "Unexpected Rust answer for script='$script' proto='$proto': expected '$expected', got '${resp.answer}'",
            )
        }
    }
}
