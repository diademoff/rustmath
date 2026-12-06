package org.rustmath.ui

import androidx.compose.foundation.focusable
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.fillMaxSize
import androidx.compose.runtime.Composable
import androidx.compose.runtime.CompositionLocalProvider
import androidx.compose.runtime.LaunchedEffect
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.remember
import androidx.compose.runtime.rememberCoroutineScope
import androidx.compose.runtime.setValue
import androidx.compose.ui.Modifier
import androidx.compose.ui.focus.FocusRequester
import androidx.compose.ui.focus.focusRequester
import androidx.compose.ui.input.key.Key
import androidx.compose.ui.input.key.KeyEvent
import androidx.compose.ui.input.key.KeyEventType
import androidx.compose.ui.input.key.isCtrlPressed
import androidx.compose.ui.input.key.isMetaPressed
import androidx.compose.ui.input.key.isShiftPressed
import androidx.compose.ui.input.key.key
import androidx.compose.ui.input.key.onPreviewKeyEvent
import androidx.compose.ui.input.key.type
import androidx.compose.ui.input.key.utf16CodePoint
import androidx.compose.ui.platform.LocalClipboardManager
import androidx.compose.ui.text.AnnotatedString
import org.rustmath.editor.engine.EditorCommand
import org.rustmath.state.ActiveScreen
import org.rustmath.state.RustMathController
import org.rustmath.ui.i18n.uiStringsFor
import org.rustmath.ui.math.LocalFormulaLocale
import org.rustmath.ui.screens.ExamplesSheet
import org.rustmath.ui.screens.HistorySheet
import org.rustmath.ui.screens.InputScreen
import org.rustmath.ui.screens.SettingsSheet
import org.rustmath.ui.screens.StepsScreen
import org.rustmath.ui.theme.RustMathTheme

@Suppress("DEPRECATION")
@Composable
fun RustMathApp(
    modifier: Modifier = Modifier,
) {
    val scope = rememberCoroutineScope()
    val controller = remember { RustMathController(scope) }
    val strings = uiStringsFor(controller.locale)
    val clipboard = LocalClipboardManager.current
    val focusRequester = remember { FocusRequester() }

    var showExamples by remember { mutableStateOf(false) }
    var showHistory by remember { mutableStateOf(false) }
    var showSettings by remember { mutableStateOf(false) }

    LaunchedEffect(controller.activeScreen, showExamples, showHistory, showSettings) {
        if (controller.activeScreen == ActiveScreen.INPUT && !showExamples && !showHistory && !showSettings) {
            runCatching { focusRequester.requestFocus() }
        }
    }

    RustMathTheme(
        themeMode = controller.themeMode,
        useDynamicColor = controller.useDynamicColor,
    ) {
        CompositionLocalProvider(LocalFormulaLocale provides controller.locale) {
            Box(
                modifier = modifier
                    .fillMaxSize()
                    .focusRequester(focusRequester)
                    .focusable()
                    .onPreviewKeyEvent { event ->
                        handleHardwareKeyEvent(
                            event = event,
                            controller = controller,
                            readClipboard = { clipboard.getText()?.text },
                        )
                    },
            ) {
                when (controller.activeScreen) {
                    ActiveScreen.INPUT -> {
                        InputScreen(
                            controller = controller,
                            strings = strings,
                            onOpenExamples = { showExamples = true },
                            onOpenHistory = { showHistory = true },
                            onOpenSettings = { showSettings = true },
                            onPasteFromSystemClipboard = {
                                val text = clipboard.getText()?.text
                                if (!text.isNullOrBlank()) {
                                    controller.dispatch(EditorCommand.PasteText(text))
                                }
                            },
                        )
                    }

                    ActiveScreen.STEPS -> {
                        val response = controller.liveSolve
                        if (response != null && response.ok) {
                            StepsScreen(
                                response = response,
                                selectedMethodIndex = controller.selectedMethodIndex,
                                strings = strings,
                                onSelectMethod = { controller.selectedMethodIndex = it },
                                onCopySolution = { text -> clipboard.setText(AnnotatedString(text)) },
                                onBack = { controller.closeSteps() },
                            )
                        } else {
                            controller.closeSteps()
                        }
                    }
                }

                if (showExamples) {
                    ExamplesSheet(
                        locale = controller.locale,
                        strings = strings,
                        onSelect = { controller.loadExample(it) },
                        onDismiss = { showExamples = false },
                    )
                }
                if (showHistory) {
                    HistorySheet(
                        entries = controller.history,
                        strings = strings,
                        onSelect = { controller.loadHistoryEntry(it) },
                        onClear = { controller.clearHistory() },
                        onDismiss = { showHistory = false },
                    )
                }
                if (showSettings) {
                    SettingsSheet(
                        controller = controller,
                        strings = strings,
                        onDismiss = { showSettings = false },
                    )
                }
            }
        }
    }
}

private fun handleHardwareKeyEvent(
    event: KeyEvent,
    controller: RustMathController,
    readClipboard: () -> String?,
): Boolean {
    if (event.type != KeyEventType.KeyDown || controller.activeScreen != ActiveScreen.INPUT) return false
    val ctrl = event.isCtrlPressed || event.isMetaPressed

    if (ctrl) {
        return when (event.key) {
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

        Key.Backspace -> {
            controller.dispatch(EditorCommand.Backspace)
            return true
        }

        Key.Delete -> {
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
    val cmd = when {
        ch.isDigit() -> EditorCommand.InsertDigit(ch)
        ch == '.' -> EditorCommand.InsertDecimal
        ch == ',' -> EditorCommand.InsertComma
        ch == '+' -> EditorCommand.InsertOperator("+")
        ch == '-' -> EditorCommand.InsertOperator("−")
        ch == '*' -> EditorCommand.InsertOperator("·")
        ch == '/' -> EditorCommand.InsertFraction
        ch == '^' -> EditorCommand.InsertPower
        ch == '(' -> EditorCommand.InsertParens
        ch == ')' -> EditorCommand.InsertRightParen
        ch == '|' -> EditorCommand.InsertAbs
        ch == '=' -> EditorCommand.InsertRelation("=")
        ch == '<' -> EditorCommand.InsertRelation("<")
        ch == '>' -> EditorCommand.InsertRelation(">")
        ch == 'e' -> EditorCommand.InsertConstant("e")
        ch == 'π' -> EditorCommand.InsertConstant("π")
        isSupportedHardwareVarLetter(ch) -> EditorCommand.InsertVariable(ch.toString())
        else -> null
    }
    if (cmd != null) {
        controller.dispatch(cmd)
        return true
    }
    return false
}

private fun isSupportedHardwareVarLetter(ch: Char): Boolean =
    ch in 'a'..'z' || ch in 'A'..'Z' || ch in '\u0391'..'\u03A9' || ch in '\u03B1'..'\u03C9'
