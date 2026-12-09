package org.rustmath.ui.keyboard

import androidx.compose.ui.geometry.Offset
import androidx.compose.ui.geometry.Rect
import org.rustmath.editor.engine.EditorCommand
import org.rustmath.editor.headless.HeadlessEditorSession
import org.rustmath.editor.headless.KeyId
import org.rustmath.editor.headless.KeySpec
import org.rustmath.editor.headless.KeyboardTab
import org.rustmath.editor.headless.MathKeyboardLayouts
import org.rustmath.editor.model.InputValidation
import org.rustmath.model.LocaleDto
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class KeyboardGeometryAndLayoutsTest {
    @Test
    fun findNearestKeyHasZeroDeadZonesAcrossGaps() {
        val k7 = KeyHitBox(KeySpec(KeyId.DIGIT_7, "7"), Rect(0f, 0f, 90f, 96f))
        val k8 = KeyHitBox(KeySpec(KeyId.DIGIT_8, "8"), Rect(100f, 0f, 190f, 96f))
        val k4 = KeyHitBox(KeySpec(KeyId.DIGIT_4, "4"), Rect(0f, 106f, 90f, 202f))
        val boxes = listOf(k7, k8, k4)

        // Tap inside gap between 7 and 8 (x = 93 -> closer to 7; x = 97 -> closer to 8).
        assertEquals(KeyId.DIGIT_7, KeyboardGeometry.findNearestKey(boxes, Offset(93f, 48f))?.spec?.keyId)
        assertEquals(KeyId.DIGIT_8, KeyboardGeometry.findNearestKey(boxes, Offset(97f, 48f))?.spec?.keyId)
        // Tap inside vertical gap between 7 and 4 (y = 104 -> closer to 4).
        assertEquals(KeyId.DIGIT_4, KeyboardGeometry.findNearestKey(boxes, Offset(45f, 104f))?.spec?.keyId)
    }

    @Test
    fun popupHorizontalClampingAndSlideSelectionWorkAtEdges() {
        assertEquals(8f, KeyboardGeometry.computePopupLeftPx(10f, 200f, 400f, 8f))
        assertEquals(192f, KeyboardGeometry.computePopupLeftPx(390f, 200f, 400f, 8f))
        assertEquals(100f, KeyboardGeometry.computePopupLeftPx(200f, 200f, 400f, 8f))

        assertEquals(0, KeyboardGeometry.selectPopupVariantIndex(-20f, 100f, 50f, 4))
        assertEquals(0, KeyboardGeometry.selectPopupVariantIndex(120f, 100f, 50f, 4))
        assertEquals(2, KeyboardGeometry.selectPopupVariantIndex(225f, 100f, 50f, 4))
        assertEquals(3, KeyboardGeometry.selectPopupVariantIndex(500f, 100f, 50f, 4))
    }

    @Test
    fun positionalSheetKeysSupportAutoReturnDoubleTapLockAndShiftModes() {
        var st = KeyboardSheetState()
        // Single tap Pos 1 -> FUNCTIONS (unlocked) -> auto-returns to MAIN after 1 content insert.
        st = KeyboardGeometry.onSheetKeyTap(st, KeyboardTab.FUNCTIONS, nowMs = 1_000L)
        assertEquals(KeyboardTab.FUNCTIONS, st.activeTab)
        assertFalse(st.sheetLocked)
        val afterInsert = KeyboardGeometry.onContentKeyCommitted(st, autoReturnSheet = true)
        assertEquals(KeyboardTab.MAIN, afterInsert.activeTab)

        // Quick second tap on Pos 1 within 350ms -> locks FUNCTIONS (survives content insert!).
        st = KeyboardGeometry.onSheetKeyTap(st, KeyboardTab.FUNCTIONS, nowMs = 1_200L)
        assertEquals(KeyboardTab.FUNCTIONS, st.activeTab)
        assertTrue(st.sheetLocked)
        st = KeyboardGeometry.onContentKeyCommitted(st, autoReturnSheet = true)
        assertEquals(KeyboardTab.FUNCTIONS, st.activeTab)
        assertTrue(st.sheetLocked)

        // Tap Pos 1 again -> returns cleanly to MAIN.
        st = KeyboardGeometry.onSheetKeyTap(st, KeyboardTab.FUNCTIONS, nowMs = 2_000L)
        assertEquals(KeyboardTab.MAIN, st.activeTab)
        assertFalse(st.sheetLocked)

        // Long-press Pos 2 -> opens ABC locked; test Shift One-Shot and Caps Lock.
        st = KeyboardGeometry.onSheetKeyLongPress(st, KeyboardTab.ABC)
        assertEquals(KeyboardTab.ABC, st.activeTab)
        assertTrue(st.sheetLocked)

        st = KeyboardGeometry.onShiftTap(st, nowMs = 3_000L)
        assertEquals(ShiftMode.ONE_SHOT, st.shiftMode)
        st = KeyboardGeometry.onContentKeyCommitted(st, autoReturnSheet = true)
        assertEquals(ShiftMode.OFF, st.shiftMode)
        assertEquals(KeyboardTab.ABC, st.activeTab)

        st = KeyboardGeometry.onShiftTap(st, nowMs = 4_000L)
        st = KeyboardGeometry.onShiftTap(st, nowMs = 4_180L)
        assertEquals(ShiftMode.LOCKED, st.shiftMode)
        st = KeyboardGeometry.onContentKeyCommitted(st, autoReturnSheet = true)
        assertEquals(ShiftMode.LOCKED, st.shiftMode)
    }

    @Test
    fun allThreeSheetsHaveExactlyFourRowsFullAbcAlphabetAndRuNotationWithCanonicalProtocol() {
        for (locale in listOf(LocaleDto.EN, LocaleDto.RU)) {
            assertEquals(4, MathKeyboardLayouts.rowsFor(KeyboardTab.MAIN, locale).size)
            assertEquals(4, MathKeyboardLayouts.rowsFor(KeyboardTab.FUNCTIONS, locale).size)
            assertEquals(4, MathKeyboardLayouts.rowsFor(KeyboardTab.ABC, locale).size)
        }

        val abcLower = MathKeyboardLayouts.rowsFor(KeyboardTab.ABC, uppercase = false).flatMap { it.keys }
        val letters = abcLower.mapNotNull { it.label.singleOrNull()?.takeIf { c -> c in 'a'..'z' } }.toSet()
        assertEquals(('a'..'z').toSet(), letters, "ABC sheet must contain all 26 Latin letters")

        val greekFlicks = abcLower.mapNotNull { it.flickUp?.label }.toSet()
        assertTrue(setOf("α", "β", "γ", "δ", "θ", "λ", "μ", "π", "σ", "φ", "ω").all { it in greekFlicks })

        // Verify `p ↑π` emits constant `\pi`, not variable `π`.
        val pKey = assertNotNull(abcLower.firstOrNull { it.label == "p" })
        val piSession = HeadlessEditorSession()
        piSession.dispatch(assertNotNull(pKey.flickUp).command())
        assertEquals("{\\pi}", piSession.toProtocol())

        // Verify RU locale labels on `ƒ` and `123` emit canonical wire protocol names.
        val ruFnKeys = MathKeyboardLayouts.rowsFor(KeyboardTab.FUNCTIONS, LocaleDto.RU).flatMap { it.keys }
        val tanKey = assertNotNull(ruFnKeys.firstOrNull { it.keyId == KeyId.TAN })
        assertEquals("tg", tanKey.label)
        assertEquals("arctg", tanKey.flickUp?.label)
        assertEquals(EditorCommand.InsertFunction("tan", 1), tanKey.primaryCommand())
        assertEquals(EditorCommand.InsertFunction("atan", 1), tanKey.flickUp?.command())

        val log10Key = assertNotNull(ruFnKeys.firstOrNull { it.keyId == KeyId.LOG10 })
        assertEquals("lg", log10Key.label)
        assertEquals(EditorCommand.InsertFunction("log10", 1), log10Key.primaryCommand())

        val ruFrac = assertNotNull(MathKeyboardLayouts.rowsFor(KeyboardTab.MAIN, LocaleDto.RU).flatMap { it.keys }.firstOrNull { it.keyId == KeyId.FRACTION })
        assertEquals(":", ruFrac.flickUp?.label)
        assertEquals(EditorCommand.InsertOperator("÷"), ruFrac.flickUp?.command())

        // Verify `|□|` carries no misleading `∞` flick hint, while `□²`/`□ⁿ` expose `□³`/`□⁻¹` on long-press.
        val mainKeys = MathKeyboardLayouts.rowsFor(KeyboardTab.MAIN, LocaleDto.RU).flatMap { it.keys }
        val absKey = assertNotNull(mainKeys.firstOrNull { it.keyId == KeyId.ABS })
        assertEquals(null, absKey.flickUp)
        assertTrue(absKey.variants.isEmpty())
        val sqKey = assertNotNull(mainKeys.firstOrNull { it.keyId == KeyId.SQUARE })
        assertEquals(listOf(KeyId.CUBE), sqKey.longPressVariants().map { it.keyId })
        val powKey = assertNotNull(mainKeys.firstOrNull { it.keyId == KeyId.POWER })
        assertEquals(listOf(KeyId.RECIPROCAL), powKey.longPressVariants().map { it.keyId })
    }

    @Test
    fun allGridKeysFlicksAndVariantsExecuteCleanlyWithoutSilentFallbacks() {
        val allKeys = (
            MathKeyboardLayouts.rowsFor(KeyboardTab.MAIN, LocaleDto.RU) +
                MathKeyboardLayouts.rowsFor(KeyboardTab.FUNCTIONS, LocaleDto.RU) +
                MathKeyboardLayouts.rowsFor(KeyboardTab.ABC, LocaleDto.RU)
            ).flatMap { it.keys }

        for (spec in allKeys) {
            if (spec.keyId == KeyId.SHIFT) continue
            val s = HeadlessEditorSession()
            if (spec.keyId == KeyId.RPAREN) s.runScript("( x")
            if (spec.keyId == KeyId.SUBSCRIPT) s.runScript("a")
            s.dispatch(spec.primaryCommand())
            assertFalse(s.state.isEmpty, "Dead primary key: ${spec.keyId} (${spec.label})")

            spec.flickUp?.let { flick ->
                val sf = HeadlessEditorSession()
                sf.dispatch(flick.command())
                assertFalse(sf.state.isEmpty, "Dead flick-up key: ${flick.keyId} (${flick.label})")
            }
            spec.variants.forEach { variant ->
                val sv = HeadlessEditorSession()
                sv.dispatch(variant.command())
                assertFalse(sv.state.isEmpty, "Dead variant key: ${variant.keyId} (${variant.label})")
            }
        }

        // Unhandled UI-only keys must fail loudly rather than silently emitting MoveRight.
        assertFailsWith<IllegalStateException> { MathKeyboardLayouts.commandFor(KeyId.SHIFT) }
        assertFailsWith<IllegalStateException> { MathKeyboardLayouts.commandFor(KeyId.VAR_CUSTOM) }

        // Subscript `_` must never create standalone `{_}` or falsely Ready `{a_}`, while `a_1` serializes cleanly.
        val sub = HeadlessEditorSession()
        sub.runScript("_")
        assertTrue(sub.state.isEmpty)
        sub.runScript("a _")
        assertTrue(sub.validation() is InputValidation.Incomplete, "Trailing underscore must be Incomplete")
        sub.runScript("1")
        assertEquals("{a_1}", sub.toProtocol())
        assertTrue(sub.validation() is InputValidation.Ready)
    }
}
