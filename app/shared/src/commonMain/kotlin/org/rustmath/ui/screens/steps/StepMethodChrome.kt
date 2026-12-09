package org.rustmath.ui.screens.steps

import androidx.compose.animation.core.animateFloatAsState
import androidx.compose.animation.core.tween
import androidx.compose.foundation.clickable
import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.Row
import androidx.compose.foundation.layout.Spacer
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.height
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.size
import androidx.compose.foundation.shape.RoundedCornerShape
import androidx.compose.material3.AssistChip
import androidx.compose.material3.AssistChipDefaults
import androidx.compose.material3.DropdownMenu
import androidx.compose.material3.DropdownMenuItem
import androidx.compose.material3.ExperimentalMaterial3Api
import androidx.compose.material3.HorizontalDivider
import androidx.compose.material3.Icon
import androidx.compose.material3.IconButton
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.ModalBottomSheet
import androidx.compose.material3.Surface
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.runtime.getValue
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.text.style.TextOverflow
import androidx.compose.ui.unit.dp
import org.rustmath.model.ConditionalBranchDto
import org.rustmath.model.PropertySectionDto
import org.rustmath.model.SolveResponse
import org.rustmath.model.StepCardDto
import org.rustmath.model.TextSpanDto
import org.rustmath.ui.i18n.UiStrings
import org.rustmath.ui.icons.RustMathIcons

internal data class MethodOption(
    val methodId: String,
    val label: String,
    val answer: String,
    val answerSpans: List<TextSpanDto>,
    val alternativeForms: List<String>,
    val alternativeFormSpans: List<List<TextSpanDto>>,
    val domain: String,
    val domainSpans: List<TextSpanDto>,
    val verified: Boolean,
    val confidence: String,
    val confidenceLabel: String,
    val branches: List<ConditionalBranchDto>,
    val structuredSections: List<PropertySectionDto>,
    val steps: List<StepCardDto>,
)

internal fun buildMethodOptions(r: SolveResponse): List<MethodOption> =
    listOf(
        MethodOption(
            r.methodId, r.methodLabel.ifBlank { r.methodId }, r.answer, r.answerSpans, r.alternativeForms,
            r.alternativeFormSpans, r.domain, r.domainSpans, r.verified, r.confidence, r.confidenceLabel,
            r.branches, r.structuredSections, r.steps,
        ),
    ) + r.alternatives.map { a ->
        MethodOption(
            a.methodId, a.methodLabel.ifBlank { a.methodId }, a.answer, a.answerSpans, a.alternativeForms,
            a.alternativeFormSpans, a.domain, a.domainSpans, a.verified, a.confidence, a.confidenceLabel,
            a.branches, a.structuredSections, a.steps,
        )
    }

@Composable
internal fun ExportMenuButton(
    expanded: Boolean,
    strings: UiStrings,
    onExpand: () -> Unit,
    onDismiss: () -> Unit,
    onUnicode: () -> Unit,
    onMarkdown: () -> Unit,
    onLatex: () -> Unit,
) {
    Box {
        IconButton(onClick = onExpand, modifier = Modifier.size(48.dp)) {
            Icon(RustMathIcons.Copy, contentDescription = strings.copy)
        }
        DropdownMenu(expanded = expanded, onDismissRequest = onDismiss) {
            DropdownMenuItem(text = { Text(strings.exportUnicode) }, onClick = onUnicode)
            DropdownMenuItem(text = { Text(strings.exportMarkdown) }, onClick = onMarkdown)
            DropdownMenuItem(text = { Text(strings.exportLatex) }, onClick = onLatex)
        }
    }
}

@Composable
internal fun MethodStripRow(
    methodLabel: String,
    methodCount: Int,
    selectedIndex: Int,
    strings: UiStrings,
    showBottomDivider: Boolean = true,
    onOpenPicker: () -> Unit,
) {
    val scheme = MaterialTheme.colorScheme
    Column(modifier = Modifier.fillMaxWidth()) {
        Row(
            verticalAlignment = Alignment.CenterVertically,
            horizontalArrangement = Arrangement.spacedBy(8.dp),
            modifier = Modifier
                .fillMaxWidth()
                .padding(horizontal = 16.dp, vertical = 8.dp),
        ) {
            Text(
                text = methodLabel,
                style = MaterialTheme.typography.titleMedium,
                color = scheme.onSurfaceVariant,
                maxLines = 2,
                overflow = TextOverflow.Ellipsis,
                modifier = Modifier.weight(1f),
            )
            if (methodCount > 1) {
                AssistChip(
                    onClick = onOpenPicker,
                    label = { Text("${selectedIndex + 1}/$methodCount", style = MaterialTheme.typography.labelLarge) },
                    leadingIcon = {
                        Icon(
                            imageVector = RustMathIcons.SwapHoriz,
                            contentDescription = strings.chooseMethod,
                            modifier = Modifier.size(16.dp),
                        )
                    },
                    colors = AssistChipDefaults.assistChipColors(leadingIconContentColor = scheme.primary),
                )
            }
        }
        val dividerAlpha by animateFloatAsState(
            targetValue = if (showBottomDivider) 0.45f else 0f,
            animationSpec = tween(200),
            label = "method_strip_divider",
        )
        HorizontalDivider(
            thickness = 1.dp,
            color = scheme.outlineVariant.copy(alpha = dividerAlpha),
            modifier = Modifier.padding(horizontal = 16.dp),
        )
    }
}

@OptIn(ExperimentalMaterial3Api::class)
@Composable
internal fun MethodPickerSheet(
    methods: List<MethodOption>,
    selectedIndex: Int,
    strings: UiStrings,
    onSelect: (Int) -> Unit,
    onDismiss: () -> Unit,
) {
    val scheme = MaterialTheme.colorScheme
    ModalBottomSheet(onDismissRequest = onDismiss) {
        Column(
            verticalArrangement = Arrangement.spacedBy(8.dp),
            modifier = Modifier
                .fillMaxWidth()
                .padding(horizontal = 20.dp, vertical = 8.dp),
        ) {
            Text(strings.chooseMethod, style = MaterialTheme.typography.titleLarge)
            methods.forEachIndexed { idx, option ->
                val selected = idx == selectedIndex
                Surface(
                    shape = RoundedCornerShape(14.dp),
                    color = if (selected) scheme.primaryContainer else scheme.surfaceContainerLow,
                    modifier = Modifier
                        .fillMaxWidth()
                        .clickable { onSelect(idx) },
                ) {
                    Row(
                        verticalAlignment = Alignment.CenterVertically,
                        horizontalArrangement = Arrangement.spacedBy(12.dp),
                        modifier = Modifier.padding(14.dp),
                    ) {
                        Column(modifier = Modifier.weight(1f)) {
                            Text(
                                text = option.label,
                                style = MaterialTheme.typography.titleMedium,
                                color = if (selected) scheme.onPrimaryContainer else scheme.onSurface,
                            )
                            Text(
                                text = strings.verifiedStepsCount(option.steps.size),
                                style = MaterialTheme.typography.labelMedium,
                                color = if (selected) scheme.onPrimaryContainer.copy(alpha = 0.8f) else scheme.onSurfaceVariant,
                            )
                        }
                        if (selected) {
                            Icon(
                                imageVector = RustMathIcons.Check,
                                contentDescription = null,
                                tint = scheme.onPrimaryContainer,
                                modifier = Modifier.size(20.dp),
                            )
                        }
                    }
                }
            }
            Spacer(Modifier.height(20.dp))
        }
    }
}
