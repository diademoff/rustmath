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

    when (event.key) {
        Key.DirectionLeft -> {
            controller.dispatch(if (event.isShiftPressed) EditorCommand.SelectLeft else EditorCommand.MoveLeft)
            return true
        }

        Key.DirectionRight -> {
            controller.dispatch(if (event.isShiftPressed) EditorCommand.SelectRight else EditorCommand.MoveRight)
            return true
        }

        Key.DirectionUp -> {
            controller.dispatch(EditorCommand.MoveUp)
            return true
        }

        Key.DirectionDown -> {
            controller.dispatch(EditorCommand.MoveDown)
            return true
        }

        Key.MoveHome -> {
            controller.dispatch(EditorCommand.MoveToStart)
            return true
        }

        Key.MoveEnd -> {
            controller.dispatch(EditorCommand.MoveToEnd)
            return true
        }

        Key.Escape -> {
            controller.dispatch(EditorCommand.ClearSelection)
            return true
        }

        Key.Spacebar -> {
            controller.onHardwareKeyboardUsed()
            controller.dispatch(EditorCommand.SpaceKey)
            return true
        }

        Key.Backspace -> {
            controller.onHardwareKeyboardUsed()
            controller.dispatch(EditorCommand.Backspace)
            return true
        }

        Key.Delete -> {
            controller.onHardwareKeyboardUsed()
            controller.dispatch(EditorCommand.DeleteForward)
            return true
        }

        Key.Tab -> {
            controller.dispatch(EditorCommand.JumpNextSlot)
            return true
        }

        Key.Enter, Key.NumPadEnter -> {
            controller.onEnterPressed()
            return true
        }

        else -> Unit
    }

    val cp = event.utf16CodePoint
    if (cp <= 0) return false
    val ch = cp.toChar()
    if (!isHandledPrintableHardwareChar(ch)) return false
    controller.onHardwareKeyboardUsed()
    controller.dispatch(EditorCommand.HardwareTypeChar(ch))
    return true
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
