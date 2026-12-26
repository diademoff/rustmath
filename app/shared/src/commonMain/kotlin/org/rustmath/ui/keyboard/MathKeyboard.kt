package org.rustmath.ui.keyboard

import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.Spacer
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.height
import androidx.compose.foundation.layout.navigationBarsPadding
import androidx.compose.foundation.layout.padding
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Surface
import androidx.compose.runtime.Composable
import androidx.compose.runtime.LaunchedEffect
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.remember
import androidx.compose.runtime.setValue
import androidx.compose.ui.Modifier
import androidx.compose.ui.geometry.Rect
import androidx.compose.ui.unit.dp
import org.rustmath.editor.engine.EditorCommand
import org.rustmath.editor.headless.KeyId
import org.rustmath.editor.headless.KeyboardTab
import org.rustmath.editor.headless.MathKeyboardLayouts
import org.rustmath.editor.model.ContextCapabilities
import org.rustmath.editor.model.InputValidation
import org.rustmath.model.LocaleDto
import org.rustmath.ui.MathLayout
import org.rustmath.ui.i18n.UiStrings

/**
 * Three-sheet (`123` / `ƒ` / `abc`) zero-dead-zone mathematical keyboard with constant height
 * across all sheets, fixed `40.dp` top strip, flick-up + press-slide-release popups,
 * 2D cursor trackpad, accelerating backspace, and contextual enter key.
 */
@Composable
fun MathKeyboard(
    activeTab: KeyboardTab,
    locale: LocaleDto,
    validation: InputValidation,
    capabilities: ContextCapabilities,
    isFormulaEmpty: Boolean,
    strings: UiStrings,
    onSelectTab: (KeyboardTab) -> Unit,
    onCommand: (EditorCommand) -> Unit,
    onJumpEmptySlot: () -> Unit,
    onEnterAction: () -> Unit,
    modifier: Modifier = Modifier,
    gridCollapsed: Boolean = false,
    onExpandGrid: (() -> Unit)? = null,
    errorStatusText: String? = null,
    enterShakeTick: Int = 0,
    onInspectKeyBounds: ((String, Rect) -> Unit)? = null,
) = MathLayout {
    var sheetState by remember { mutableStateOf(KeyboardSheetState(activeTab = activeTab)) }

    // Synchronize external tab changes while keeping local lock/shift state coherent.
    LaunchedEffect(activeTab) {
        if (sheetState.activeTab != activeTab) {
            sheetState = sheetState.copy(activeTab = activeTab, sheetLocked = false)
        }
    }

    fun updateSheetState(next: KeyboardSheetState) {
        // A second key can arrive before the parent recomposes with the previous selection.
        val changedTab = sheetState.activeTab != next.activeTab
        sheetState = next
        if (changedTab) onSelectTab(next.activeTab)
    }

    val rows = remember(sheetState.activeTab, locale, sheetState.isUppercase) {
        MathKeyboardLayouts.rowsFor(
            tab = sheetState.activeTab,
            locale = locale,
            uppercase = sheetState.isUppercase,
        )
    }

    Surface(
        color = MaterialTheme.colorScheme.surfaceContainer,
        tonalElevation = 2.dp,
        modifier = modifier.fillMaxWidth(),
    ) {
        Column(
            modifier = Modifier
                .fillMaxWidth()
                .navigationBarsPadding()
                .padding(bottom = 6.dp),
        ) {
            KeyboardTopStrip(
                validation = validation,
                capabilities = capabilities,
                isFormulaEmpty = isFormulaEmpty,
                errorStatusText = errorStatusText,
                strings = strings,
                showExpandKeyboard = gridCollapsed && onExpandGrid != null,
                onExpandKeyboard = onExpandGrid,
                onJumpEmptySlot = onJumpEmptySlot,
                onCommand = onCommand,
            )

            if (!gridCollapsed) {
                Column(
                    modifier = Modifier
                        .fillMaxWidth()
                        .padding(horizontal = 6.dp, vertical = 2.dp),
                ) {
                    KeyboardTouchSurface(
                        rows = rows,
                        selectionActive = capabilities.hasSelection,
                        shiftMode = sheetState.shiftMode,
                        onCommitKey = { spec, variant, nowMs ->
                            if (spec.keyId == KeyId.SHIFT && variant == null) {
                                updateSheetState(KeyboardGeometry.onShiftTap(sheetState, nowMs))
                            } else {
                                val cmd = variant?.command() ?: spec.primaryCommand()
                                onCommand(cmd)
                                updateSheetState(KeyboardGeometry.onContentKeyCommitted(sheetState, spec.autoReturnSheet))
                            }
                        },
                        onInspectKeyBounds = onInspectKeyBounds,
                    )
                    Spacer(Modifier.height(6.dp))
                    KeyboardControlRow(
                        sheetState = sheetState,
                        validation = validation,
                        enterShakeTick = enterShakeTick,
                        strings = strings,
                        onSheetKeyTap = { owned, nowMs ->
                            updateSheetState(KeyboardGeometry.onSheetKeyTap(sheetState, owned, nowMs))
                        },
                        onSheetKeyLongPress = { owned ->
                            updateSheetState(KeyboardGeometry.onSheetKeyLongPress(sheetState, owned))
                        },
                        onCommand = onCommand,
                        onEnterAction = onEnterAction,
                        onInspectKeyBounds = onInspectKeyBounds,
                    )
                }
            }
        }
    }
}
