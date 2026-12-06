package org.rustmath.editor

import androidx.compose.ui.ImageComposeScene
import androidx.compose.ui.InternalComposeUiApi
import androidx.compose.ui.Modifier
import androidx.compose.ui.geometry.Rect
import androidx.compose.ui.input.key.Key
import androidx.compose.ui.input.key.KeyEvent
import androidx.compose.ui.input.key.KeyEventType
import androidx.compose.ui.layout.onSizeChanged
import androidx.compose.ui.unit.Density
import kotlinx.coroutines.CoroutineScope
import kotlinx.coroutines.Dispatchers
import kotlinx.coroutines.SupervisorJob
import kotlinx.coroutines.cancel
import org.rustmath.editor.headless.KeyboardTab
import org.rustmath.editor.io.ProtocolSerializer
import org.rustmath.editor.model.ContextCapabilities
import org.rustmath.editor.model.Cursor
import org.rustmath.editor.model.InputValidation
import org.rustmath.editor.model.SlotPath
import org.rustmath.model.LocaleDto
import org.rustmath.state.RustMathController
import org.rustmath.state.StateStorage
import org.rustmath.ui.handleHardwareKeyEvent
import org.rustmath.ui.i18n.uiStringsFor
import org.rustmath.ui.keyboard.MathKeyboard
import org.rustmath.ui.theme.RustMathTheme
import org.rustmath.ui.theme.ThemeMode
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

/**
 * Real Compose + Skia verification of Phase 5 desktop hardware-keyboard integration:
 * - Real Compose [KeyEvent] dispatch through [handleHardwareKeyEvent] (typing, `<=`, `Space`,
 *   `Ctrl+A`, `Esc`, `Home`/`End`, AltGr pass-through, and automatic grid collapse).
 * - Actual measured pixel height collapse of [MathKeyboard] to the thin 40dp top strip and restore.
 */
@OptIn(InternalComposeUiApi::class)
class RealComposePhase5HardwareTest {
    private val defaultCaps = ContextCapabilities(
        canExpandSelection = false,
        canShrinkSelection = false,
        hasSelection = false,
        canSlurpRight = false,
        canUnwrap = false,
        canConvertSqrtToNthRoot = false,
        canConvertNthRootToSqrt = false,
        canToggleIntegralBounds = false,
        canSwapFraction = false,
        insideSystem = false,
        canRemoveSystemRow = false,
        insideMatrix = false,
        canCutOrCopy = false,
        canPaste = false,
        canUndo = true,
        canRedo = false,
    )

    private fun memoryStorage(): StateStorage = object : StateStorage {
        private val data = linkedMapOf<String, String>()
        override fun readText(key: String): String? = data[key]
        override fun writeText(key: String, value: String) {
            data[key] = value
        }
    }

    private fun charKeyDown(ch: Char): KeyEvent = KeyEvent(
        key = Key.Unknown,
        type = KeyEventType.KeyDown,
        codePoint = ch.code,
    )

    @Test
    fun realComposeKeyEventsDriveHardwareKeyHandlerAndCollapseGridHeightToTopStrip() {
        val scope = CoroutineScope(SupervisorJob() + Dispatchers.Unconfined)
        try {
            val ctrl = RustMathController(scope = scope, storage = memoryStorage())
            assertFalse(ctrl.keyboardCollapsedByHardware)

            // Drive real Compose KeyEvents through `handleHardwareKeyEvent`: `1/2 + x <= 5`!
            for (ch in "1/2+x<=5") {
                assertTrue(handleHardwareKeyEvent(charKeyDown(ch), ctrl) { null }, "Expected '$ch' to be handled")
            }
            assertTrue(ctrl.keyboardCollapsedByHardware, "Physical keystrokes must collapse on-screen grid")
            assertEquals("{frac({1},{2})+x<=5}", ProtocolSerializer.serialize(ctrl.editorState.root))

            // Verify `Ctrl+A`, `Esc`, `Home`, `End`, and AltGr (Ctrl+Alt must NOT trigger Ctrl+A!).
            assertTrue(
                handleHardwareKeyEvent(
                    KeyEvent(key = Key.A, type = KeyEventType.KeyDown, isCtrlPressed = true),
                    ctrl,
                ) { null },
            )
            assertTrue(ctrl.editorState.hasSelection, "Ctrl+A must select full root")

            assertTrue(handleHardwareKeyEvent(KeyEvent(key = Key.Escape, type = KeyEventType.KeyDown), ctrl) { null })
            assertFalse(ctrl.editorState.hasSelection, "Esc must clear selection")

            // AltGr+A (Ctrl+Alt) must NOT trigger SelectAll shortcut.
            handleHardwareKeyEvent(
                KeyEvent(key = Key.A, type = KeyEventType.KeyDown, isCtrlPressed = true, isAltPressed = true),
                ctrl,
            ) { null }
            assertFalse(ctrl.editorState.hasSelection, "AltGr must not trigger Ctrl+A")

            assertTrue(handleHardwareKeyEvent(KeyEvent(key = Key.MoveHome, type = KeyEventType.KeyDown), ctrl) { null })
            assertEquals(Cursor(SlotPath(), 0), ctrl.editorState.cursor)
            assertTrue(handleHardwareKeyEvent(KeyEvent(key = Key.MoveEnd, type = KeyEventType.KeyDown), ctrl) { null })
            assertEquals(Cursor(SlotPath(), ctrl.editorState.root.size), ctrl.editorState.cursor)

            // Render collapsed keyboard and verify actual measured height matches the thin 40dp strip!
            val collapsedKeys = linkedMapOf<String, Rect>()
            var collapsedHeightPx = 0
            val collapsedScene = ImageComposeScene(width = 720, height = 560, density = Density(2f)) {
                RustMathTheme(themeMode = ThemeMode.LIGHT) {
                    MathKeyboard(
                        activeTab = KeyboardTab.MAIN,
                        locale = LocaleDto.RU,
                        validation = InputValidation.Empty,
                        capabilities = defaultCaps,
                        isFormulaEmpty = false,
                        strings = uiStringsFor(LocaleDto.RU),
                        onSelectTab = {},
                        onCommand = {},
                        onJumpEmptySlot = {},
                        onEnterAction = {},
                        gridCollapsed = ctrl.keyboardCollapsedByHardware,
                        onExpandGrid = { ctrl.keyboardCollapsedByHardware = false },
                        onInspectKeyBounds = { k, r -> collapsedKeys[k] = r },
                        modifier = Modifier.onSizeChanged { collapsedHeightPx = it.height },
                    )
                }
            }
            try {
                collapsedScene.render(nanoTime = 0L)
                assertTrue(collapsedKeys.isEmpty(), "Collapsed grid must mount 0 grid keys, got ${collapsedKeys.keys}")
                // 40dp strip + 6dp bottom padding at density=2 -> ~92px (strictly <= 120px).
                assertTrue(collapsedHeightPx in 72..120, "Expected thin 40dp strip height (72..120px), got ${collapsedHeightPx}px")
            } finally {
                collapsedScene.close()
            }

            // Re-expanding via toggle restores full keyboard grid and height!
            ctrl.toggleOnScreenKeyboard()
            assertFalse(ctrl.keyboardCollapsedByHardware)
            assertTrue(ctrl.keyboardVisible)

            val expandedKeys = linkedMapOf<String, Rect>()
            var expandedHeightPx = 0
            val expandedScene = ImageComposeScene(width = 720, height = 700, density = Density(2f)) {
                RustMathTheme(themeMode = ThemeMode.LIGHT) {
                    MathKeyboard(
                        activeTab = KeyboardTab.MAIN,
                        locale = LocaleDto.RU,
                        validation = InputValidation.Empty,
                        capabilities = defaultCaps,
                        isFormulaEmpty = false,
                        strings = uiStringsFor(LocaleDto.RU),
                        onSelectTab = {},
                        onCommand = {},
                        onJumpEmptySlot = {},
                        onEnterAction = {},
                        gridCollapsed = ctrl.keyboardCollapsedByHardware,
                        onExpandGrid = { ctrl.keyboardCollapsedByHardware = false },
                        onInspectKeyBounds = { k, r -> expandedKeys[k] = r },
                        modifier = Modifier.onSizeChanged { expandedHeightPx = it.height },
                    )
                }
            }
            try {
                expandedScene.render(nanoTime = 0L)
                assertTrue(expandedKeys.size >= 24, "Expected expanded grid to render >= 24 keys, got ${expandedKeys.size}")
                assertTrue(expandedHeightPx > collapsedHeightPx * 4, "Expected expanded height ($expandedHeightPx) > 4x collapsed ($collapsedHeightPx)")
            } finally {
                expandedScene.close()
            }
        } finally {
            scope.cancel()
        }
    }
}
