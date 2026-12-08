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
import androidx.compose.ui.input.key.onPreviewKeyEvent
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
                        if (response != null && response.ok && !response.isPreview) {
                            StepsScreen(
                                response = response,
                                selectedMethodIndex = controller.selectedMethodIndex,
                                strings = strings,
                                onSelectMethod = { controller.selectedMethodIndex = it },
                                onCopySolution = { text -> clipboard.setText(AnnotatedString(text)) },
                                onBack = { controller.closeSteps() },
                                expandAllSubstepsByDefault = controller.expandAllSubstepsByDefault,
                                stepDetailLevel = controller.stepDetailLevel,
                                onStepDetailLevelChange = { controller.updateStepDetailLevel(it) },
                                onOpenInEditor = { proto -> controller.openInEditor(proto) },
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
