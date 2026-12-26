package org.rustmath.ui.screens.steps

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
import androidx.compose.material3.AssistChip
import androidx.compose.material3.AssistChipDefaults
import androidx.compose.material3.DropdownMenu
import androidx.compose.material3.DropdownMenuItem
import androidx.compose.material3.ExperimentalMaterial3Api
import androidx.compose.material3.Icon
import androidx.compose.material3.IconButton
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.SheetState
import androidx.compose.material3.Surface
import androidx.compose.material3.Text
import androidx.compose.material3.rememberModalBottomSheetState
import androidx.compose.runtime.Composable
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.draw.drawBehind
import androidx.compose.ui.text.style.TextOverflow
import org.rustmath.model.ConditionalBranchDto
import org.rustmath.model.PlotDataDto
import org.rustmath.model.PropertySectionDto
import org.rustmath.model.SolveResponse
import org.rustmath.model.StepCardDto
import org.rustmath.model.TextSpanDto
import org.rustmath.ui.glass.FluidModalBottomSheet
import org.rustmath.ui.i18n.UiStrings
import org.rustmath.ui.icons.RustMathIcons
import org.rustmath.ui.motion.FluidMotion
import org.rustmath.ui.motion.PRESS_SCALE_ROW
import org.rustmath.ui.motion.lazyAnimateFloatAsState
import org.rustmath.ui.motion.pressBounce
import org.rustmath.ui.motion.rememberFluidHaptics
import org.rustmath.ui.theme.FluidEmphasis
import org.rustmath.ui.theme.FluidShapes
import org.rustmath.ui.theme.FluidSize
import org.rustmath.ui.theme.FluidSpacing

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

internal fun SolveResponse.plotForMethod(methodIndex: Int): PlotDataDto? {
    val graph = plot ?: return null
    if (!ok || isPreview) return null
    val hasLinkedMarker = graph.markers.any { it.stepIndex != null } ||
        graph.paramSlider?.snapshots?.any { snap -> snap.markers.any { it.stepIndex != null } } == true
    if (!hasLinkedMarker) return graph
    if (!verified || !verify.passed) return null
    fun sanitize(marker: org.rustmath.model.PlotMarkerDto): org.rustmath.model.PlotMarkerDto {
        val index = marker.stepIndex ?: return marker
        val step = steps.getOrNull(index)
        return if (methodIndex == 0 && step?.index == index && step.verified && step.confidence == "proved") {
            marker
        } else {
            marker.copy(stepIndex = null)
        }
    }
    return graph.copy(
        markers = graph.markers.map(::sanitize),
        paramSlider = graph.paramSlider?.let { slider ->
            slider.copy(snapshots = slider.snapshots.map { snap -> snap.copy(markers = snap.markers.map(::sanitize)) })
        },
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
        IconButton(onClick = onExpand, modifier = Modifier.size(FluidSize.TouchTarget)) {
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
    val haptics = rememberFluidHaptics()
    Column(modifier = Modifier.fillMaxWidth()) {
        Row(
            verticalAlignment = Alignment.CenterVertically,
            horizontalArrangement = Arrangement.spacedBy(FluidSpacing.Small),
            modifier = Modifier
                .fillMaxWidth()
                .padding(horizontal = FluidSpacing.Screen, vertical = FluidSpacing.Small),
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
                    onClick = { haptics.tick(); onOpenPicker() },
                    modifier = Modifier.pressBounce(),
                    label = { Text("${selectedIndex + 1}/$methodCount", style = MaterialTheme.typography.labelLarge) },
                    leadingIcon = {
                        Icon(
                            imageVector = RustMathIcons.SwapHoriz,
                            contentDescription = strings.chooseMethod,
                            modifier = Modifier.size(FluidSize.IconSmall),
                        )
                    },
                    colors = AssistChipDefaults.assistChipColors(leadingIconContentColor = scheme.primary),
                )
            }
        }
        val dividerAlpha = lazyAnimateFloatAsState(if (showBottomDivider) FluidEmphasis.Divider else 0f, FluidMotion.Snappy)
        val dividerColor = scheme.outlineVariant
        Box(
            modifier = Modifier
                .padding(horizontal = FluidSpacing.Screen)
                .fillMaxWidth()
                .height(FluidSize.Hairline)
                .drawBehind { drawRect(dividerColor.copy(alpha = dividerAlpha.value.coerceIn(0f, 1f))) },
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
    sheetState: SheetState = rememberModalBottomSheetState(),
) {
    val scheme = MaterialTheme.colorScheme
    val haptics = rememberFluidHaptics()
    FluidModalBottomSheet(onDismissRequest = onDismiss, sheetState = sheetState) {
        Column(
            verticalArrangement = Arrangement.spacedBy(FluidSpacing.Small),
            modifier = Modifier
                .fillMaxWidth()
                .padding(horizontal = FluidSpacing.Screen, vertical = FluidSpacing.Small),
        ) {
            Text(strings.chooseMethod, style = MaterialTheme.typography.titleLarge)
            methods.forEachIndexed { idx, option ->
                val selected = idx == selectedIndex
                Surface(
                    shape = FluidShapes.CardCompact,
                    color = if (selected) scheme.primaryContainer else scheme.surfaceContainerLow,
                    modifier = Modifier
                        .fillMaxWidth()
                        .pressBounce(pressedScale = PRESS_SCALE_ROW)
                        .clickable { haptics.confirm(); onSelect(idx) },
                ) {
                    Row(
                        verticalAlignment = Alignment.CenterVertically,
                        horizontalArrangement = Arrangement.spacedBy(FluidSpacing.Medium),
                        modifier = Modifier.padding(FluidSpacing.Card),
                    ) {
                        Column(modifier = Modifier.weight(1f)) {
                            Text(
                                text = option.label,
                                style = MaterialTheme.typography.titleMedium,
                                color = if (selected) scheme.onPrimaryContainer else scheme.onSurface,
                            )
                            Text(
                                text = strings.stepsCount(option.steps.size),
                                style = MaterialTheme.typography.labelMedium,
                                color = if (selected) scheme.onPrimaryContainer else scheme.onSurfaceVariant,
                            )
                        }
                        if (selected) {
                            Icon(
                                imageVector = RustMathIcons.Check,
                                contentDescription = null,
                                tint = scheme.onPrimaryContainer,
                                modifier = Modifier.size(FluidSize.IconMedium),
                            )
                        }
                    }
                }
            }
            Spacer(Modifier.height(FluidSpacing.Large))
        }
    }
}
