package org.rustmath.ui.math

import androidx.compose.foundation.clickable
import androidx.compose.foundation.horizontalScroll
import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Row
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.rememberScrollState
import androidx.compose.foundation.shape.RoundedCornerShape
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Surface
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.draw.clip
import androidx.compose.ui.draw.drawWithContent
import androidx.compose.ui.geometry.CornerRadius
import androidx.compose.ui.geometry.Offset
import androidx.compose.ui.geometry.Rect
import androidx.compose.ui.geometry.Size
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.semantics.Role
import androidx.compose.ui.semantics.contentDescription
import androidx.compose.ui.semantics.semantics
import androidx.compose.ui.text.font.FontWeight
import androidx.compose.ui.unit.dp
import org.rustmath.editor.engine.EditorCommand
import org.rustmath.editor.model.ContextCapabilities
import org.rustmath.editor.model.Cursor
import org.rustmath.editor.model.NormalizedRange
import org.rustmath.ui.i18n.UiStrings

internal const val SELECTION_HANDLE_RADIUS_DP = 6.5f
internal const val SELECTION_HANDLE_DROP_FACTOR = 0.85f
internal const val SELECTION_HANDLE_TOUCH_SLOP_DP = 22f

/**
 * Pure overlay drawing teardrop selection handles (for touch selections) and the live
 * `MoveRange` drop caret indicator — strictly zero layout shift.
 */
internal fun Modifier.selectionHandlesAndDropOverlay(
    selection: NormalizedRange?,
    showTouchHandles: Boolean,
    dragDropTarget: Cursor?,
    caretMap: CaretMap?,
    primaryColor: Color,
    dropColor: Color,
): Modifier {
    if (caretMap == null) return this
    return drawWithContent {
        drawContent()
        if (selection != null && !selection.isEmpty && showTouchHandles && dragDropTarget == null) {
            val startA = caretMap.anchorFor(Cursor(selection.path, selection.start))
            val endA = caretMap.anchorFor(Cursor(selection.path, selection.end))
            val r = SELECTION_HANDLE_RADIUS_DP.dp.toPx()
            val stemW = 2.dp.toPx()
            if (startA != null) {
                drawLine(primaryColor, Offset(startA.x, startA.yTop), Offset(startA.x, startA.yBottom), stemW)
                drawCircle(primaryColor, radius = r, center = Offset(startA.x, startA.yBottom + r * SELECTION_HANDLE_DROP_FACTOR))
            }
            if (endA != null) {
                drawLine(primaryColor, Offset(endA.x, endA.yTop), Offset(endA.x, endA.yBottom), stemW)
                drawCircle(primaryColor, radius = r, center = Offset(endA.x, endA.yBottom + r * SELECTION_HANDLE_DROP_FACTOR))
            }
        }
        if (dragDropTarget != null) {
            val dropA = caretMap.anchorFor(dragDropTarget) ?: return@drawWithContent
            val barW = 3.dp.toPx()
            val rawH = (dropA.yBottom - dropA.yTop).coerceIn(18.dp.toPx(), 44.dp.toPx())
            val top = dropA.midY - rawH * 0.5f
            drawRoundRect(
                color = dropColor,
                topLeft = Offset(dropA.x - barW * 0.5f, top),
                size = Size(barW, rawH),
                cornerRadius = CornerRadius(1.5.dp.toPx()),
            )
            drawCircle(dropColor, radius = 3.8.dp.toPx(), center = Offset(dropA.x, top))
            drawCircle(dropColor, radius = 3.8.dp.toPx(), center = Offset(dropA.x, top + rawH))
        }
    }
}

/**
 * Floating contextual action bar anchored above an active formula selection:
 * `Cut | Copy | Delete` + contextual structural verbs (`Root degree` on `Root`, `Limits` on `IntegralNode`).
 */
@Composable
internal fun FloatingSelectionActionBar(
    capabilities: ContextCapabilities,
    strings: UiStrings,
    onCommand: (EditorCommand) -> Unit,
    modifier: Modifier = Modifier,
    onInspectBounds: ((String, Rect) -> Unit)? = null,
) {
    Surface(
        shape = RoundedCornerShape(14.dp),
        color = MaterialTheme.colorScheme.surfaceContainerHigh,
        tonalElevation = 4.dp,
        shadowElevation = 4.dp,
        modifier = modifier.reportBounds("sel_bar", onInspectBounds),
    ) {
        Row(
            verticalAlignment = Alignment.CenterVertically,
            horizontalArrangement = Arrangement.spacedBy(2.dp),
            modifier = Modifier
                .horizontalScroll(rememberScrollState())
                .padding(horizontal = 4.dp, vertical = 3.dp),
        ) {
            ToolbarVerbButton(
                label = strings.cut,
                tag = "sel_bar:cut",
                onInspectBounds = onInspectBounds,
                onClick = { onCommand(EditorCommand.Cut) },
            )
            ToolbarVerbButton(
                label = strings.copy,
                tag = "sel_bar:copy",
                onInspectBounds = onInspectBounds,
                onClick = { onCommand(EditorCommand.Copy) },
            )
            // Backspace deletes the active selection cleanly in one undo step.
            ToolbarVerbButton(
                label = strings.deleteLabel,
                tag = "sel_bar:delete",
                onInspectBounds = onInspectBounds,
                onClick = { onCommand(EditorCommand.Backspace) },
            )
            if (capabilities.canConvertSqrtToNthRoot || capabilities.canConvertNthRootToSqrt) {
                ToolbarVerbButton(
                    label = strings.rootDegreeVerb,
                    tag = "sel_bar:root_degree",
                    accent = true,
                    onInspectBounds = onInspectBounds,
                    onClick = { onCommand(EditorCommand.ToggleRootDegree) },
                )
            }
            if (capabilities.canToggleIntegralBounds) {
                ToolbarVerbButton(
                    label = strings.integralLimitsVerb,
                    tag = "sel_bar:integral_limits",
                    accent = true,
                    onInspectBounds = onInspectBounds,
                    onClick = { onCommand(EditorCommand.ToggleIntegralBounds) },
                )
            }
        }
    }
}

@Composable
private fun ToolbarVerbButton(
    label: String,
    tag: String,
    accent: Boolean = false,
    onInspectBounds: ((String, Rect) -> Unit)?,
    onClick: () -> Unit,
) {
    Text(
        text = label,
        style = MaterialTheme.typography.labelLarge,
        fontWeight = if (accent) FontWeight.SemiBold else FontWeight.Medium,
        color = if (accent) MaterialTheme.colorScheme.primary else MaterialTheme.colorScheme.onSurface,
        modifier = Modifier
            .clip(RoundedCornerShape(10.dp))
            .clickable(role = Role.Button, onClick = onClick)
            .semantics { contentDescription = label }
            .reportBounds(tag, onInspectBounds)
            .padding(horizontal = 10.dp, vertical = 6.dp),
    )
}
