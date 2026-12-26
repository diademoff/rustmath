package org.rustmath.ui

import androidx.compose.runtime.snapshots.Snapshot
import androidx.compose.ui.InternalComposeUiApi
import androidx.compose.ui.graphics.Canvas
import androidx.compose.ui.graphics.ImageBitmap
import androidx.compose.ui.input.key.Key
import androidx.compose.ui.input.key.KeyEvent
import androidx.compose.ui.input.key.KeyEventType
import androidx.compose.ui.platform.PlatformContext
import androidx.compose.ui.scene.CanvasLayersComposeScene
import androidx.compose.ui.semantics.SemanticsActions
import androidx.compose.ui.semantics.SemanticsConfiguration
import androidx.compose.ui.semantics.SemanticsNode
import androidx.compose.ui.semantics.SemanticsOwner
import androidx.compose.ui.semantics.SemanticsProperties
import androidx.compose.ui.semantics.getOrNull
import androidx.compose.ui.unit.IntSize
import kotlinx.coroutines.CoroutineScope
import kotlinx.coroutines.cancel
import kotlinx.coroutines.test.StandardTestDispatcher
import org.rustmath.editor.engine.EditorCommand
import org.rustmath.editor.headless.KeyboardTab
import org.rustmath.state.RustMathController
import org.rustmath.state.StateStorage
import org.rustmath.ui.i18n.uiStringsFor
import org.rustmath.ui.screens.InputScreen
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

@OptIn(InternalComposeUiApi::class)
class InputKeyboardFocusTest {
    private val scope = CoroutineScope(StandardTestDispatcher())
    private val controller = RustMathController(scope, storage = object : StateStorage {
        override fun readText(key: String): String? = null
        override fun writeText(key: String, value: String) = Unit
    })
    private val strings = uiStringsFor(controller.locale)
    private lateinit var owner: SemanticsOwner
    private val platform = object : PlatformContext by PlatformContext.Empty {
        override val semanticsOwnerListener = object : PlatformContext.SemanticsOwnerListener {
            override fun onSemanticsOwnerAppended(semanticsOwner: SemanticsOwner) { owner = semanticsOwner }
            override fun onSemanticsOwnerRemoved(semanticsOwner: SemanticsOwner) = Unit
            override fun onSemanticsChange(semanticsOwner: SemanticsOwner) = Unit
            override fun onLayoutChange(semanticsOwner: SemanticsOwner, semanticsNodeId: Int) = Unit
        }
    }
    private val scene = CanvasLayersComposeScene(size = IntSize(600, 900), platformContext = platform)
    private val canvas = Canvas(ImageBitmap(600, 900))
    private var time = 0L

    @Test
    fun emptyEditorAllowsTraversalBothWaysAndStillHandlesTypingAndSlots() = withInput {
        val editor = strings.formulaEditorLabel
        assertTrue(focused(editor))
        for (shift in listOf(false, true)) {
            press(Key.Tab, shift)
            assertFalse(focused(editor))
            press(Key.Tab, !shift)
            assertTrue(focused(editor))
        }
        controller.dispatch(EditorCommand.InsertFraction)
        val first = controller.editorState.cursor
        press(Key.Tab)
        assertTrue(focused(editor))
        assertEquals(1, controller.editorState.cursor.path.lastStep()?.slotIndex)
        press(Key.Tab)
        assertEquals(first, controller.editorState.cursor)
        press(Key.Unknown, codePoint = '7'.code)
        assertTrue(controller.keyboardCollapsedByHardware)
        assertEquals(1, controller.editorState.cursor.index)
    }

    @Test
    fun controlsActivateOnceWithoutSendingSpaceOrEnterToEditor() = withInput {
        controller.dispatch(EditorCommand.InsertDigit('1'))
        controller.dispatch(EditorCommand.InsertDigit('2'))
        render()
        focus(strings.tabFunctions)
        press(Key.Enter, repeatDown = true)
        assertEquals(KeyboardTab.FUNCTIONS, controller.activeTab)
        press(Key.Spacebar)
        assertEquals(KeyboardTab.MAIN, controller.activeTab)
        press(Key.Tab)
        assertTrue(focused(strings.tabAbc))
        press(Key.NumPadEnter)
        assertEquals(KeyboardTab.ABC, controller.activeTab)
        focus(strings.backspaceLabel)
        press(Key.Spacebar, repeatDown = true)
        assertEquals(1, controller.editorState.cursor.index)
        assertFalse(controller.keyboardCollapsedByHardware)
        assertTrue(node(strings.backspaceLabel)[SemanticsActions.OnClick].action!!.invoke())
        assertTrue(controller.editorState.isEmpty)
    }

    @Test
    fun returningToTheMainSheetBeforeTheNextFrameUpdatesTheController() = withInput {
        focus(strings.tabFunctions)
        press(Key.Enter, drawFrame = false)
        assertEquals(KeyboardTab.FUNCTIONS, controller.activeTab)
        press(Key.Spacebar)
        assertEquals(KeyboardTab.MAIN, controller.activeTab)
        assertTrue(focused(strings.tabFunctions))
    }

    private fun withInput(check: () -> Unit) {
        try {
            scene.setContent { InputScreen(controller, strings, {}, {}, {}, {}) }
            render()
            render()
            check()
        } finally {
            scene.close()
            scope.cancel()
        }
    }

    private fun render() {
        Snapshot.sendApplyNotifications()
        scene.render(canvas, time)
        time += 1_000_000_000L
    }

    private fun press(
        key: Key,
        shift: Boolean = false,
        codePoint: Int = 0,
        repeatDown: Boolean = false,
        drawFrame: Boolean = true,
    ) {
        val down = KeyEvent(key = key, type = KeyEventType.KeyDown, isShiftPressed = shift, codePoint = codePoint)
        scene.sendKeyEvent(down)
        if (repeatDown) scene.sendKeyEvent(down)
        scene.sendKeyEvent(KeyEvent(key = key, type = KeyEventType.KeyUp, isShiftPressed = shift))
        if (drawFrame) render()
    }

    private fun focus(label: String) {
        assertTrue(node(label)[SemanticsActions.RequestFocus].action!!.invoke())
        render()
        assertTrue(focused(label))
    }

    private fun focused(label: String) = node(label)[SemanticsProperties.Focused]

    private fun node(label: String) = assertNotNull(owner.rootSemanticsNode.find(label), label)

    private fun SemanticsNode.find(label: String): SemanticsConfiguration? =
        if (config.getOrNull(SemanticsProperties.ContentDescription)?.contains(label) == true) config
        else children.firstNotNullOfOrNull { it.find(label) }
}
