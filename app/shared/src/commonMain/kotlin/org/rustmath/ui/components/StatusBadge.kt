package org.rustmath.ui.components

import androidx.compose.foundation.background
import androidx.compose.foundation.layout.padding
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.ui.Modifier
import org.rustmath.ui.theme.FluidShapes
import org.rustmath.ui.theme.FluidSpacing
import org.rustmath.ui.theme.FluidTone
import org.rustmath.ui.theme.LocalSemanticColors

/** A localized verdict remains legible independently of color. */
@Composable
internal fun StatusBadge(
    label: String,
    tone: FluidTone = LocalSemanticColors.current.success,
    modifier: Modifier = Modifier,
) {
    Text(
        text = label,
        style = MaterialTheme.typography.labelMedium,
        color = tone.ink,
        modifier = modifier
            .background(tone.container, FluidShapes.Pill)
            .padding(horizontal = FluidSpacing.Small, vertical = FluidSpacing.Tight),
    )
}
