package org.rustmath.ui.plot

import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.ExperimentalLayoutApi
import androidx.compose.foundation.layout.FlowRow
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.sizeIn
import androidx.compose.foundation.selection.selectable
import androidx.compose.foundation.selection.selectableGroup
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Slider
import androidx.compose.material3.Surface
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.draw.clip
import androidx.compose.ui.semantics.Role
import androidx.compose.ui.semantics.contentDescription
import androidx.compose.ui.semantics.semantics
import androidx.compose.ui.semantics.stateDescription
import androidx.compose.ui.text.font.FontWeight
import androidx.compose.ui.text.style.TextDirection
import kotlin.math.roundToInt
import org.rustmath.model.PlotParamSliderDto
import org.rustmath.model.PlotParamSnapshotDto
import org.rustmath.ui.MathLayout
import org.rustmath.ui.motion.pressBounce
import org.rustmath.ui.motion.rememberFluidHaptics
import org.rustmath.ui.theme.FluidShapes
import org.rustmath.ui.theme.FluidSize
import org.rustmath.ui.theme.FluidSpacing

/**
 * Discrete parameter exploration controls backed solely by pre-verified snapshots.
 */
@OptIn(ExperimentalLayoutApi::class)
@Composable
internal fun PlotParamSliderControls(
    slider: PlotParamSliderDto,
    selectedIndex: Int,
    onSelectIndex: (Int) -> Unit,
    modifier: Modifier = Modifier,
) {
    val snapshots = slider.snapshots
    if (snapshots.size < 2) return
    val clamped = selectedIndex.coerceIn(0, snapshots.lastIndex)
    val current = snapshots[clamped]
    val haptics = rememberFluidHaptics()

    Column(
        verticalArrangement = Arrangement.spacedBy(FluidSpacing.Small),
        modifier = modifier.fillMaxWidth(),
    ) {
        SnapshotLabels(current)
        Slider(
            value = clamped.toFloat(),
            onValueChange = { raw ->
                val next = raw.roundToInt().coerceIn(0, snapshots.lastIndex)
                if (next != clamped) {
                    haptics.tick()
                    onSelectIndex(next)
                }
            },
            valueRange = 0f..snapshots.lastIndex.toFloat(),
            steps = (snapshots.size - 2).coerceAtLeast(0),
            modifier = Modifier.fillMaxWidth().semantics {
                contentDescription = slider.paramName
                stateDescription = listOf(plotMathText(current.paramValueLabel), current.regimeLabel)
                    .filter { it.isNotBlank() }.joinToString(", ")
            },
        )

        val chipIndices = snapshots.indices.filter { idx -> snapshots.size <= 7 || snapshots[idx].critical }
        if (chipIndices.isNotEmpty()) {
            FlowRow(
                modifier = Modifier.selectableGroup(),
                horizontalArrangement = Arrangement.spacedBy(FluidSpacing.Small),
                verticalArrangement = Arrangement.spacedBy(FluidSpacing.Small),
            ) {
                chipIndices.forEach { idx ->
                    SnapshotChip(snapshots[idx].paramValueLabel, idx == clamped) {
                        if (idx != clamped) {
                            haptics.tick()
                            onSelectIndex(idx)
                        }
                    }
                }
            }
        }
    }
}

@OptIn(ExperimentalLayoutApi::class)
@Composable
private fun SnapshotLabels(current: PlotParamSnapshotDto) {
    val scheme = MaterialTheme.colorScheme
    FlowRow(
        modifier = Modifier.fillMaxWidth(),
        horizontalArrangement = Arrangement.spacedBy(FluidSpacing.Small),
        verticalArrangement = Arrangement.spacedBy(FluidSpacing.Small),
        itemVerticalAlignment = Alignment.CenterVertically,
    ) {
        Surface(shape = FluidShapes.Chip, color = scheme.primaryContainer) {
            MathLayout {
                PlotMathText(
                    text = current.paramValueLabel,
                    style = MaterialTheme.typography.labelLarge,
                    fontWeight = FontWeight.SemiBold,
                    color = scheme.onPrimaryContainer,
                    modifier = Modifier.padding(horizontal = FluidSpacing.Medium, vertical = FluidSpacing.Tight),
                )
            }
        }
        if (current.regimeLabel.isNotBlank()) {
            Surface(
                shape = FluidShapes.Chip,
                color = if (current.critical) scheme.tertiaryContainer else scheme.secondaryContainer,
            ) {
                Text(
                    text = current.regimeLabel,
                    style = MaterialTheme.typography.labelMedium.copy(textDirection = TextDirection.ContentOrLtr),
                    color = if (current.critical) scheme.onTertiaryContainer else scheme.onSecondaryContainer,
                    modifier = Modifier.padding(horizontal = FluidSpacing.Medium, vertical = FluidSpacing.Tight),
                )
            }
        }
    }
}

@Composable
private fun SnapshotChip(label: String, active: Boolean, onClick: () -> Unit) {
    val scheme = MaterialTheme.colorScheme
    Surface(
        shape = FluidShapes.Chip,
        color = if (active) scheme.primaryContainer else scheme.surfaceContainerHigh,
        modifier = Modifier.clip(FluidShapes.Chip).pressBounce()
            .selectable(selected = active, role = Role.RadioButton, onClick = onClick),
    ) {
        Box(Modifier.sizeIn(minWidth = FluidSize.TouchTarget, minHeight = FluidSize.TouchTarget), contentAlignment = Alignment.Center) {
            MathLayout {
                PlotMathText(
                    text = label,
                    style = MaterialTheme.typography.labelMedium,
                    fontWeight = if (active) FontWeight.SemiBold else FontWeight.Normal,
                    color = if (active) scheme.onPrimaryContainer else scheme.onSurface,
                    modifier = Modifier.padding(horizontal = FluidSpacing.Small, vertical = FluidSpacing.Tight),
                )
            }
        }
    }
}
