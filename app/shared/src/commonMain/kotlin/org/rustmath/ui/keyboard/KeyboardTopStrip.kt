package org.rustmath.ui.keyboard

import androidx.compose.foundation.clickable
import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.Row
import androidx.compose.foundation.layout.fillMaxHeight
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.height
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.size
import androidx.compose.foundation.layout.width
import androidx.compose.foundation.shape.RoundedCornerShape
import androidx.compose.material3.Icon
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.draw.alpha
import androidx.compose.ui.draw.clip
import androidx.compose.ui.semantics.Role
import androidx.compose.ui.semantics.contentDescription
import androidx.compose.ui.semantics.semantics
import androidx.compose.ui.text.style.TextOverflow
import androidx.compose.ui.unit.dp
import org.rustmath.editor.engine.EditorCommand
import org.rustmath.editor.model.ContextCapabilities
import org.rustmath.editor.model.InputValidation
import org.rustmath.ui.i18n.UiStrings
import org.rustmath.ui.icons.RustMathIcons

/**
 * Fixed `40.dp` top strip (never swaps content when selection changes):
 * - Left: quiet status / tappable "Fill □" jump hint / solver error feedback.
 * - Right: fixed `48.dp`-wide Undo · Redo · Clear targets under the thumb.
 */
@Composable
internal fun KeyboardTopStrip(
    validation: InputValidation,
    capabilities: ContextCapabilities,
    isFormulaEmpty: Boolean,
    errorStatusText: String?,
    strings: UiStrings,
    showExpandKeyboard: Boolean = false,
    onExpandKeyboard: (() -> Unit)? = null,
    onJumpEmptySlot: () -> Unit,
    onCommand: (EditorCommand) -> Unit,
    modifier: Modifier = Modifier,
) {
    val hasEmptySlot = validation is InputValidation.Incomplete && validation.firstEmptySlot != null
    val statusText = when {
        !errorStatusText.isNullOrBlank() -> errorStatusText
        hasEmptySlot -> strings.fillSlotShortHint
        validation is InputValidation.Incomplete -> strings.finishExpressionHint
        else -> ""
    }
    val statusColor = when {
        !errorStatusText.isNullOrBlank() -> MaterialTheme.colorScheme.error
        hasEmptySlot -> MaterialTheme.colorScheme.primary
        else -> MaterialTheme.colorScheme.onSurfaceVariant
    }

    Row(
        verticalAlignment = Alignment.CenterVertically,
        horizontalArrangement = Arrangement.SpaceBetween,
        modifier = modifier
            .fillMaxWidth()
            .height(40.dp)
            .padding(horizontal = 6.dp),
    ) {
        Box(
            contentAlignment = Alignment.CenterStart,
            modifier = Modifier
                .weight(1f)
                .fillMaxHeight()
                .clip(RoundedCornerShape(8.dp))
                .then(if (hasEmptySlot) Modifier.clickable(onClick = onJumpEmptySlot) else Modifier)
                .padding(horizontal = 6.dp),
        ) {
            if (statusText.isNotEmpty()) {
                Text(
                    text = statusText,
                    style = MaterialTheme.typography.labelLarge,
                    color = statusColor,
                    maxLines = 1,
                    overflow = TextOverflow.Ellipsis,
                )
            }
        }

        Row(verticalAlignment = Alignment.CenterVertically) {
            if (showExpandKeyboard && onExpandKeyboard != null) {
                TopStripIconButton(
                    enabled = true,
                    contentDesc = strings.toggleKeyboardLabel,
                    onClick = onExpandKeyboard,
                ) {
                    Icon(RustMathIcons.KeyboardToggle, contentDescription = null, modifier = Modifier.size(19.dp))
                }
            }
            TopStripIconButton(
                enabled = capabilities.canUndo,
                contentDesc = strings.undoLabel,
                onClick = { onCommand(EditorCommand.Undo) },
            ) {
                Icon(RustMathIcons.Undo, contentDescription = null, modifier = Modifier.size(19.dp))
            }
            TopStripIconButton(
                enabled = capabilities.canRedo,
                contentDesc = strings.redoLabel,
                onClick = { onCommand(EditorCommand.Redo) },
            ) {
                Icon(RustMathIcons.Redo, contentDescription = null, modifier = Modifier.size(19.dp))
            }
            TopStripIconButton(
                enabled = !isFormulaEmpty,
                contentDesc = strings.clearAllLabel,
                onClick = { onCommand(EditorCommand.ClearAll) },
            ) {
                Icon(RustMathIcons.Close, contentDescription = null, modifier = Modifier.size(18.dp))
            }
        }
    }
}

@Composable
private fun TopStripIconButton(
    enabled: Boolean,
    contentDesc: String,
    onClick: () -> Unit,
    icon: @Composable () -> Unit,
) {
    Box(
        contentAlignment = Alignment.Center,
        modifier = Modifier
            .width(48.dp)
            .fillMaxHeight()
            .clip(RoundedCornerShape(10.dp))
            .alpha(if (enabled) 1f else 0.35f)
            .clickable(enabled = enabled, role = Role.Button, onClick = onClick)
            .semantics { contentDescription = contentDesc },
    ) {
        icon()
    }
}
