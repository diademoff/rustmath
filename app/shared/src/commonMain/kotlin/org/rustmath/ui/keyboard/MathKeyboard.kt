package org.rustmath.ui.keyboard

import androidx.compose.foundation.ExperimentalFoundationApi
import androidx.compose.foundation.background
import androidx.compose.foundation.combinedClickable
import androidx.compose.foundation.horizontalScroll
import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.PaddingValues
import androidx.compose.foundation.layout.Row
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.height
import androidx.compose.foundation.layout.navigationBarsPadding
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.size
import androidx.compose.foundation.rememberScrollState
import androidx.compose.foundation.shape.RoundedCornerShape
import androidx.compose.material3.AssistChip
import androidx.compose.material3.AssistChipDefaults
import androidx.compose.material3.Icon
import androidx.compose.material3.IconButton
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Surface
import androidx.compose.material3.Text
import androidx.compose.material3.TextButton
import androidx.compose.runtime.Composable
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.remember
import androidx.compose.runtime.setValue
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.draw.clip
import androidx.compose.ui.hapticfeedback.HapticFeedbackType
import androidx.compose.ui.platform.LocalDensity
import androidx.compose.ui.platform.LocalHapticFeedback
import androidx.compose.ui.text.font.FontWeight
import androidx.compose.ui.unit.IntOffset
import androidx.compose.ui.unit.dp
import androidx.compose.ui.unit.sp
import androidx.compose.ui.window.Popup
import androidx.compose.ui.window.PopupProperties
import org.rustmath.editor.engine.EditorCommand
import org.rustmath.editor.headless.KeyId
import org.rustmath.editor.headless.KeySpec
import org.rustmath.editor.headless.KeyboardTab
import org.rustmath.editor.headless.MathKeyboardLayouts
import org.rustmath.editor.model.ContextCapabilities
import org.rustmath.ui.i18n.UiStrings
import org.rustmath.ui.icons.RustMathIcons

private val WRAPPER_KEY_IDS = setOf(
    KeyId.FRACTION, KeyId.SQRT, KeyId.CUBE_ROOT, KeyId.NTH_ROOT,
    KeyId.SQUARE, KeyId.POWER, KeyId.CUBE, KeyId.RECIPROCAL,
    KeyId.LPAREN, KeyId.ABS, KeyId.LN, KeyId.LOG10, KeyId.LOG_BASE,
    KeyId.SIN, KeyId.COS, KeyId.TAN,
)

@Composable
fun MathKeyboard(
    activeTab: KeyboardTab,
    capabilities: ContextCapabilities,
    strings: UiStrings,
    onSelectTab: (KeyboardTab) -> Unit,
    onCommand: (EditorCommand) -> Unit,
    modifier: Modifier = Modifier,
) {
    val haptics = LocalHapticFeedback.current

    Surface(
        color = MaterialTheme.colorScheme.surfaceContainer,
        tonalElevation = 2.dp,
        modifier = modifier.fillMaxWidth(),
    ) {
        Column(
            modifier = Modifier
                .fillMaxWidth()
                .navigationBarsPadding()
                .padding(bottom = 8.dp),
        ) {
            // 1. Contextual structural actions bar (appears whenever structural actions are relevant)
            ContextActionsBar(
                capabilities = capabilities,
                strings = strings,
                onCommand = { cmd ->
                    haptics.performHapticFeedback(HapticFeedbackType.TextHandleMove)
                    onCommand(cmd)
                },
            )

            // 2. Mode tabs + 2D arrows + Undo/Redo utility strip
            KeyboardUtilityBar(
                activeTab = activeTab,
                capabilities = capabilities,
                strings = strings,
                onSelectTab = onSelectTab,
                onCommand = { cmd ->
                    haptics.performHapticFeedback(HapticFeedbackType.TextHandleMove)
                    onCommand(cmd)
                },
            )

            // 3. Key grid with long-press variant popups
            val grid = MathKeyboardLayouts.gridFor(activeTab)
            Column(
                verticalArrangement = Arrangement.spacedBy(6.dp),
                modifier = Modifier
                    .fillMaxWidth()
                    .padding(horizontal = 8.dp, vertical = 4.dp),
            ) {
                grid.forEach { rowSpecs ->
                    Row(
                        horizontalArrangement = Arrangement.spacedBy(6.dp),
                        modifier = Modifier.fillMaxWidth(),
                    ) {
                        rowSpecs.forEach { spec ->
                            MathKeyButton(
                                spec = spec,
                                selectionActive = capabilities.hasSelection,
                                onCommand = { cmd ->
                                    haptics.performHapticFeedback(HapticFeedbackType.TextHandleMove)
                                    onCommand(cmd)
                                },
                                onLongPressFeedback = {
                                    haptics.performHapticFeedback(HapticFeedbackType.LongPress)
                                },
                                modifier = Modifier.weight(1f),
                            )
                        }
                    }
                }
            }
        }
    }
}

@Composable
private fun ContextActionsBar(
    capabilities: ContextCapabilities,
    strings: UiStrings,
    onCommand: (EditorCommand) -> Unit,
) {
    val hasAny = capabilities.canExpandSelection ||
        capabilities.canShrinkSelection ||
        capabilities.hasSelection ||
        capabilities.canSlurpRight ||
        capabilities.canConvertSqrtToNthRoot ||
        capabilities.canConvertNthRootToSqrt ||
        capabilities.canSwapFraction ||
        capabilities.canUnwrap ||
        capabilities.insideSystem ||
        capabilities.canCutOrCopy ||
        capabilities.canPaste ||
        capabilities.canUndo ||
        capabilities.canRedo

    if (!hasAny) return

    Row(
        verticalAlignment = Alignment.CenterVertically,
        modifier = Modifier
            .fillMaxWidth()
            .padding(horizontal = 8.dp, vertical = 4.dp),
    ) {
        Row(
            horizontalArrangement = Arrangement.spacedBy(6.dp),
            verticalAlignment = Alignment.CenterVertically,
            modifier = Modifier
                .weight(1f)
                .horizontalScroll(rememberScrollState()),
        ) {
            if (capabilities.canSlurpRight) {
                ContextChip(
                    label = strings.slurpRight,
                    highlighted = true,
                    onClick = { onCommand(EditorCommand.SlurpRight) },
                )
            }
            if (capabilities.canExpandSelection) {
                ContextChip(
                    label = strings.selectBlock,
                    highlighted = capabilities.hasSelection,
                    onClick = { onCommand(EditorCommand.ExpandSelection) },
                )
            }
            if (capabilities.hasSelection) {
                ContextChip(
                    label = strings.selectLeft,
                    onClick = { onCommand(EditorCommand.SelectLeft) },
                )
                ContextChip(
                    label = strings.selectRight,
                    onClick = { onCommand(EditorCommand.SelectRight) },
                )
            }
            if (capabilities.canShrinkSelection) {
                ContextChip(
                    label = strings.shrinkSel,
                    onClick = { onCommand(EditorCommand.ShrinkSelection) },
                )
            }
            if (capabilities.canConvertSqrtToNthRoot) {
                ContextChip(
                    label = strings.toCubeRoot,
                    highlighted = true,
                    onClick = { onCommand(EditorCommand.ConvertSqrtToNthRoot("3")) },
                )
            }
            if (capabilities.canConvertNthRootToSqrt) {
                ContextChip(
                    label = strings.toSqrt,
                    onClick = { onCommand(EditorCommand.ConvertNthRootToSqrt) },
                )
            }
            if (capabilities.canSwapFraction) {
                ContextChip(
                    label = strings.swapFraction,
                    onClick = { onCommand(EditorCommand.SwapFraction) },
                )
            }
            if (capabilities.insideSystem) {
                ContextChip(
                    label = strings.addEquation,
                    onClick = { onCommand(EditorCommand.AddSystemRow) },
                )
                if (capabilities.canRemoveSystemRow) {
                    ContextChip(
                        label = strings.removeEquation,
                        onClick = { onCommand(EditorCommand.RemoveSystemRow) },
                    )
                }
            }
            if (capabilities.canUnwrap) {
                ContextChip(
                    label = strings.unwrap,
                    onClick = { onCommand(EditorCommand.UnwrapCurrent) },
                )
            }
            if (capabilities.canCutOrCopy) {
                ContextChip(label = strings.cut, onClick = { onCommand(EditorCommand.Cut) })
                ContextChip(label = strings.copy, onClick = { onCommand(EditorCommand.Copy) })
            }
            if (capabilities.canPaste) {
                ContextChip(label = strings.paste, onClick = { onCommand(EditorCommand.Paste) })
            }
        }

        // Pinned Undo / Redo controls always visible on the right edge
        Row(verticalAlignment = Alignment.CenterVertically) {
            IconButton(
                onClick = { onCommand(EditorCommand.Undo) },
                enabled = capabilities.canUndo,
                modifier = Modifier.size(36.dp),
            ) {
                Icon(RustMathIcons.Undo, contentDescription = "Undo", modifier = Modifier.size(18.dp))
            }
            IconButton(
                onClick = { onCommand(EditorCommand.Redo) },
                enabled = capabilities.canRedo,
                modifier = Modifier.size(36.dp),
            ) {
                Icon(RustMathIcons.Redo, contentDescription = "Redo", modifier = Modifier.size(18.dp))
            }
        }
    }
}

@Composable
private fun ContextChip(
    label: String,
    highlighted: Boolean = false,
    onClick: () -> Unit,
) {
    AssistChip(
        onClick = onClick,
        label = {
            Text(
                text = label,
                style = MaterialTheme.typography.labelMedium,
                maxLines = 1,
            )
        },
        colors = if (highlighted) {
            AssistChipDefaults.assistChipColors(
                containerColor = MaterialTheme.colorScheme.primaryContainer,
                labelColor = MaterialTheme.colorScheme.onPrimaryContainer,
            )
        } else {
            AssistChipDefaults.assistChipColors(
                containerColor = MaterialTheme.colorScheme.surfaceContainerLowest,
                labelColor = MaterialTheme.colorScheme.onSurface,
            )
        },
        border = null,
        modifier = Modifier.height(34.dp),
    )
}

@Composable
private fun KeyboardUtilityBar(
    activeTab: KeyboardTab,
    capabilities: ContextCapabilities,
    strings: UiStrings,
    onSelectTab: (KeyboardTab) -> Unit,
    onCommand: (EditorCommand) -> Unit,
) {
    Row(
        verticalAlignment = Alignment.CenterVertically,
        horizontalArrangement = Arrangement.SpaceBetween,
        modifier = Modifier
            .fillMaxWidth()
            .padding(horizontal = 4.dp, vertical = 2.dp),
    ) {
        // Left: mode tabs
        Row(verticalAlignment = Alignment.CenterVertically) {
            TabChip(strings.tabMain, activeTab == KeyboardTab.MAIN) { onSelectTab(KeyboardTab.MAIN) }
            TabChip(strings.tabAlgebra, activeTab == KeyboardTab.ALGEBRA) { onSelectTab(KeyboardTab.ALGEBRA) }
            TabChip(strings.tabAbc, activeTab == KeyboardTab.ABC) { onSelectTab(KeyboardTab.ABC) }
            TabChip(strings.tabCalculus, activeTab == KeyboardTab.CALCULUS) { onSelectTab(KeyboardTab.CALCULUS) }
        }

        // Right: 2D navigation arrows & jump-next-slot (fits comfortably on all phone widths)
        Row(verticalAlignment = Alignment.CenterVertically) {
            NavMiniButton("←") { onCommand(EditorCommand.MoveLeft) }
            NavMiniButton("↑") { onCommand(EditorCommand.MoveUp) }
            NavMiniButton("↓") { onCommand(EditorCommand.MoveDown) }
            NavMiniButton("→") { onCommand(EditorCommand.MoveRight) }
            NavMiniButton("↵") { onCommand(EditorCommand.JumpNextSlot) }
        }
    }
}

@Composable
private fun TabChip(label: String, selected: Boolean, onClick: () -> Unit) {
    TextButton(
        onClick = onClick,
        contentPadding = PaddingValues(horizontal = 8.dp, vertical = 2.dp),
        modifier = Modifier.height(34.dp),
    ) {
        Text(
            text = label,
            fontSize = 13.sp,
            fontWeight = if (selected) FontWeight.Bold else FontWeight.Medium,
            color = if (selected) MaterialTheme.colorScheme.primary else MaterialTheme.colorScheme.onSurfaceVariant,
        )
    }
}

@Composable
private fun NavMiniButton(symbol: String, onClick: () -> Unit) {
    TextButton(
        onClick = onClick,
        contentPadding = PaddingValues(0.dp),
        modifier = Modifier.size(34.dp),
    ) {
        Text(
            text = symbol,
            fontSize = 16.sp,
            fontWeight = FontWeight.SemiBold,
            color = MaterialTheme.colorScheme.onSurface,
        )
    }
}

@OptIn(ExperimentalFoundationApi::class)
@Composable
private fun MathKeyButton(
    spec: KeySpec,
    selectionActive: Boolean,
    onCommand: (EditorCommand) -> Unit,
    onLongPressFeedback: () -> Unit,
    modifier: Modifier = Modifier,
) {
    var showVariants by remember { mutableStateOf(false) }

    val highlightAsWrapper = selectionActive && spec.keyId in WRAPPER_KEY_IDS
    val bgColor = when {
        highlightAsWrapper -> MaterialTheme.colorScheme.primaryContainer
        spec.isTonal -> MaterialTheme.colorScheme.surfaceContainerHigh
        else -> MaterialTheme.colorScheme.surfaceContainerLowest
    }
    val fgColor = when {
        highlightAsWrapper -> MaterialTheme.colorScheme.onPrimaryContainer
        else -> MaterialTheme.colorScheme.onSurface
    }

    Box(modifier = modifier) {
        Box(
            contentAlignment = Alignment.Center,
            modifier = Modifier
                .fillMaxWidth()
                .height(48.dp)
                .clip(RoundedCornerShape(12.dp))
                .background(bgColor)
                .combinedClickable(
                    onClick = { onCommand(spec.primaryCommand()) },
                    onLongClick = {
                        if (spec.variants.isNotEmpty()) {
                            onLongPressFeedback()
                            showVariants = true
                        }
                    },
                ),
        ) {
            Text(
                text = spec.label,
                color = fgColor,
                fontSize = if (spec.label.length >= 4) 14.sp else 18.sp,
                fontWeight = if (spec.isTonal) FontWeight.Medium else FontWeight.SemiBold,
                maxLines = 1,
            )
            if (spec.variants.isNotEmpty()) {
                Text(
                    text = "⋯",
                    color = fgColor.copy(alpha = 0.55f),
                    fontSize = 11.sp,
                    modifier = Modifier
                        .align(Alignment.BottomEnd)
                        .padding(end = 5.dp, bottom = 1.dp),
                )
            }
        }

        if (showVariants && spec.variants.isNotEmpty()) {
            val popupOffsetY = with(LocalDensity.current) { -56.dp.roundToPx() }
            Popup(
                alignment = Alignment.TopCenter,
                offset = IntOffset(0, popupOffsetY),
                onDismissRequest = { showVariants = false },
                properties = PopupProperties(focusable = true),
            ) {
                Surface(
                    shape = RoundedCornerShape(14.dp),
                    color = MaterialTheme.colorScheme.surfaceContainerHighest,
                    tonalElevation = 6.dp,
                    shadowElevation = 6.dp,
                ) {
                    Row(
                        horizontalArrangement = Arrangement.spacedBy(4.dp),
                        modifier = Modifier.padding(6.dp),
                    ) {
                        spec.variants.forEach { variant ->
                            Box(
                                contentAlignment = Alignment.Center,
                                modifier = Modifier
                                    .size(width = 48.dp, height = 44.dp)
                                    .clip(RoundedCornerShape(10.dp))
                                    .background(MaterialTheme.colorScheme.surfaceContainerLowest)
                                    .combinedClickable(
                                        onClick = {
                                            showVariants = false
                                            onCommand(MathKeyboardLayouts.commandFor(variant.keyId))
                                        },
                                    ),
                            ) {
                                Text(
                                    text = variant.label,
                                    fontSize = 15.sp,
                                    fontWeight = FontWeight.SemiBold,
                                    color = MaterialTheme.colorScheme.onSurface,
                                )
                            }
                        }
                    }
                }
            }
        }
    }
}
