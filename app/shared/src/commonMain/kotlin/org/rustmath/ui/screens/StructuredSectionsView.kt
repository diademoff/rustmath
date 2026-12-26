package org.rustmath.ui.screens

import androidx.compose.animation.AnimatedVisibility
import androidx.compose.animation.expandVertically
import androidx.compose.animation.shrinkVertically
import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.Row
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.heightIn
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.size
import androidx.compose.material3.Icon
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Surface
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.remember
import androidx.compose.runtime.setValue
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.graphics.graphicsLayer
import androidx.compose.ui.semantics.Role
import androidx.compose.ui.semantics.heading
import androidx.compose.ui.semantics.role
import androidx.compose.ui.semantics.semantics
import androidx.compose.ui.semantics.stateDescription
import androidx.compose.ui.unit.IntSize
import org.rustmath.model.PropertySectionDto
import org.rustmath.ui.i18n.UiStrings
import org.rustmath.ui.i18n.uiStringsFor
import org.rustmath.ui.icons.RustMathIcons
import org.rustmath.ui.math.LocalFormulaLocale
import org.rustmath.ui.math.TextSpansView
import org.rustmath.ui.motion.FluidMotion
import org.rustmath.ui.motion.LocalMotionScale
import org.rustmath.ui.motion.lazyAnimateFloatAsState
import org.rustmath.ui.theme.FluidShapes
import org.rustmath.ui.theme.FluidSize
import org.rustmath.ui.theme.FluidSpacing
import org.rustmath.ui.theme.MathTextSize

@Composable
internal fun StructuredSectionsView(
    sections: List<PropertySectionDto>,
    expandAll: Boolean = false,
    modifier: Modifier = Modifier,
    strings: UiStrings = uiStringsFor(LocalFormulaLocale.current),
) {
    Column(modifier = modifier, verticalArrangement = Arrangement.spacedBy(FluidSpacing.Small)) {
        sections.forEachIndexed { index, section ->
            SectionCard(section, expandAll || index == 0, strings)
        }
    }
}

@Composable
private fun SectionCard(section: PropertySectionDto, initiallyExpanded: Boolean, strings: UiStrings) {
    var expanded by remember(section.id, initiallyExpanded) { mutableStateOf(initiallyExpanded) }
    val rotation = lazyAnimateFloatAsState(if (expanded) 180f else 0f, FluidMotion.Snappy)
    val resize = FluidMotion.Morph.spec<IntSize>(LocalMotionScale.current)
    val scheme = MaterialTheme.colorScheme
    Surface(shape = FluidShapes.CardCompact, color = scheme.surfaceContainerLow, modifier = Modifier.fillMaxWidth()) {
        Column {
            Surface(
                onClick = { expanded = !expanded },
                shape = FluidShapes.CardCompact,
                color = scheme.surfaceContainerLow,
                modifier = Modifier.fillMaxWidth().semantics {
                    heading()
                    role = Role.Button
                    stateDescription = if (expanded) strings.expanded else strings.collapsed
                },
            ) {
                Row(
                    verticalAlignment = Alignment.CenterVertically,
                    horizontalArrangement = Arrangement.spacedBy(FluidSpacing.Small),
                    modifier = Modifier.heightIn(min = FluidSize.TouchTarget)
                        .padding(horizontal = FluidSpacing.Card, vertical = FluidSpacing.Medium),
                ) {
                    Text(
                        text = section.title.ifBlank { section.id },
                        style = MaterialTheme.typography.titleSmall,
                        color = scheme.onSurface,
                        modifier = Modifier.weight(1f),
                    )
                    Icon(
                        imageVector = RustMathIcons.ChevronDown,
                        contentDescription = null,
                        tint = scheme.onSurfaceVariant,
                        modifier = Modifier.size(FluidSize.IconMedium).graphicsLayer { rotationZ = rotation.value },
                    )
                }
            }
            AnimatedVisibility(visible = expanded, enter = expandVertically(resize), exit = shrinkVertically(resize)) {
                Column(
                    verticalArrangement = Arrangement.spacedBy(FluidSpacing.Small),
                    modifier = Modifier.padding(start = FluidSpacing.Card, end = FluidSpacing.Card, bottom = FluidSpacing.Card),
                ) {
                    section.rows.forEach { row ->
                        Row(horizontalArrangement = Arrangement.spacedBy(FluidSpacing.Small), modifier = Modifier.fillMaxWidth()) {
                            Text(
                                text = strings.labelPrefix(row.label).trimEnd(),
                                style = MaterialTheme.typography.labelMedium,
                                color = scheme.onSurfaceVariant,
                                modifier = Modifier.weight(1f, fill = false),
                            )
                            TextSpansView(
                                spans = row.valueSpans,
                                textStyle = MaterialTheme.typography.bodyMedium,
                                mathFontSize = MathTextSize.Inline,
                                textColor = scheme.onSurface,
                                modifier = Modifier.weight(2f),
                            )
                        }
                    }
                }
            }
        }
    }
}
