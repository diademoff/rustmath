package org.rustmath.ui

import androidx.compose.ui.input.key.Key
import androidx.compose.ui.input.key.KeyEvent
import androidx.compose.ui.input.key.KeyEventType
import androidx.compose.ui.input.key.isAltPressed
import androidx.compose.ui.input.key.isCtrlPressed
import androidx.compose.ui.input.key.isMetaPressed
import androidx.compose.ui.input.key.isShiftPressed
import androidx.compose.ui.input.key.key
import androidx.compose.ui.input.key.type
import androidx.compose.ui.input.key.utf16CodePoint
import org.rustmath.editor.engine.EditorCommand
import org.rustmath.editor.engine.HardwareInputOps
import org.rustmath.editor.engine.NavigationOps
import org.rustmath.state.ActiveScreen
import org.rustmath.state.RustMathController

/**
 * Hardware keyboard event translator supporting full desktop editing shortcuts
 * (`Ctrl+A/Z/Y/W/X/C/V`, `Home`/`End`, `Shift+Left/Right`, `Esc`, `Space`),
 * linear slots (`^`, `/`, `_`), auto-name conversion, and on-screen grid auto-collapse.
 */
internal fun handleHardwareKeyEvent(
    event: KeyEvent,
    controller: RustMathController,
    readClipboard: () -> String?,
): Boolean {
    if (event.type != KeyEventType.KeyDown || controller.activeScreen != ActiveScreen.INPUT) return false
    // Exclude AltGr (reported as Ctrl+Alt on many layouts) from triggering Ctrl shortcuts.
    val ctrl = (event.isCtrlPressed && !event.isAltPressed) || event.isMetaPressed

    if (ctrl) {
        return handleShortcutKey(event, controller, readClipboard)
    }

    val command = when (event.key) {
        Key.DirectionLeft -> if (event.isShiftPressed) EditorCommand.SelectLeft else EditorCommand.MoveLeft
        Key.DirectionRight -> if (event.isShiftPressed) EditorCommand.SelectRight else EditorCommand.MoveRight
        Key.DirectionUp -> EditorCommand.MoveUp
        Key.DirectionDown -> EditorCommand.MoveDown
        Key.MoveHome -> EditorCommand.MoveToStart
        Key.MoveEnd -> EditorCommand.MoveToEnd
        Key.Escape -> EditorCommand.ClearSelection
        Key.Tab -> {
            if (event.isShiftPressed || event.isAltPressed) return false
            val state = controller.editorState
            // At root, moving to the end of plain text isn't a slot jump.
            if (state.cursor.path.isRoot) {
                val next = NavigationOps.jumpNextSlot(state.root, state.cursor)
                if (next.path.isRoot && next.index == state.root.size) return false
            }
            EditorCommand.JumpNextSlot
        }

        Key.Enter, Key.NumPadEnter -> {
            controller.onEnterPressed()
            return true
        }

        else -> {
            val edit = hardwareEditCommand(event) ?: return false
            controller.onHardwareKeyboardUsed()
            edit
        }
    }
    controller.dispatch(command)
    return true
}

private fun hardwareEditCommand(event: KeyEvent): EditorCommand? = when (event.key) {
    Key.Spacebar -> EditorCommand.SpaceKey
    Key.Backspace -> EditorCommand.Backspace
    Key.Delete -> EditorCommand.DeleteForward
    else -> {
        val cp = event.utf16CodePoint
        val ch = cp.toChar()
        if (cp > 0 && isHandledPrintableHardwareChar(ch)) EditorCommand.HardwareTypeChar(ch) else null
    }
}

private fun handleShortcutKey(
    event: KeyEvent,
    controller: RustMathController,
    readClipboard: () -> String?,
): Boolean = when (event.key) {
    Key.A -> {
        controller.dispatch(EditorCommand.SelectAll)
        true
    }

    Key.Z -> {
        controller.dispatch(if (event.isShiftPressed) EditorCommand.Redo else EditorCommand.Undo)
        true
    }

    Key.Y -> {
        controller.dispatch(EditorCommand.Redo)
        true
    }

    Key.W -> {
        controller.dispatch(EditorCommand.ExpandSelection)
        true
    }

    Key.X -> {
        controller.dispatch(EditorCommand.Cut)
        true
    }

    Key.C -> {
        controller.dispatch(EditorCommand.Copy)
        true
    }

    Key.V -> {
        if (controller.capabilities.canPaste) {
            controller.dispatch(EditorCommand.Paste)
        } else {
            readClipboard()?.let { controller.dispatch(EditorCommand.PasteText(it)) }
        }
        true
    }

    else -> false
}

private fun isHandledPrintableHardwareChar(ch: Char): Boolean =
    ch.isDigit() ||
        HardwareInputOps.isSupportedLetter(ch) ||
        ch in ".,+-−*·×÷/^_()|!°'′″π∞=<>≤≥≠ "
