package org.rustmath.ui.plot

import androidx.compose.animation.AnimatedVisibility
import androidx.compose.animation.expandVertically
import androidx.compose.animation.shrinkVertically
import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.BoxWithConstraints
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.Row
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.size
import androidx.compose.foundation.rememberScrollState
import androidx.compose.material3.Icon
import androidx.compose.material3.IconButton
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Surface
import androidx.compose.runtime.Composable
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.remember
import androidx.compose.runtime.setValue
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.draw.rotate
import androidx.compose.ui.graphics.vector.ImageVector
import androidx.compose.ui.semantics.heading
import androidx.compose.ui.semantics.semantics
import androidx.compose.ui.semantics.stateDescription
import androidx.compose.ui.unit.IntSize
import org.rustmath.ui.MathLayout
import org.rustmath.ui.components.CloseIconButton
import org.rustmath.ui.i18n.UiStrings
import org.rustmath.ui.icons.PlotIcons
import org.rustmath.ui.icons.RustMathIcons
import org.rustmath.ui.motion.FluidMotion
import org.rustmath.ui.motion.LocalMotionScale
import org.rustmath.ui.motion.pressBounce
import org.rustmath.ui.motion.rememberFluidHaptics
import org.rustmath.ui.overflowScroll
import org.rustmath.ui.theme.FluidShapes
import org.rustmath.ui.theme.FluidSize

@Composable
internal fun PlotHeader(
    title: String,
    strings: UiStrings,
    onZoom: (Float) -> Unit,
    onMove: (Float, Float) -> Unit,
    onReset: () -> Unit,
    onCollapse: (() -> Unit)?,
) {
    if (title.isNotBlank() || onCollapse != null) {
        Row(Modifier.fillMaxWidth(), verticalAlignment = Alignment.CenterVertically) {
            PlotMathText(
                text = title,
                style = MaterialTheme.typography.titleSmall,
                color = MaterialTheme.colorScheme.onSurface,
                modifier = Modifier.weight(1f).semantics { if (title.isNotBlank()) heading() },
            )
            if (onCollapse != null) CloseIconButton(strings.hideGraph, onCollapse)
        }
    }
    // Pan directions are physical axes. Keep all seven controls reachable on narrow displays.
    MathLayout {
        BoxWithConstraints(Modifier.fillMaxWidth()) {
            val compact = maxWidth < FluidSize.TouchTarget * 7
            var panOpen by remember { mutableStateOf(false) }
            val resize = FluidMotion.Morph.spec<IntSize>(LocalMotionScale.current)
            Surface(shape = FluidShapes.Control, color = MaterialTheme.colorScheme.surfaceContainerHigh) {
                Column {
                    Row(
                        Modifier.fillMaxWidth().overflowScroll(rememberScrollState()),
                        horizontalArrangement = Arrangement.SpaceEvenly,
                    ) {
                        PlotAction(PlotIcons.ZoomOut, strings.plotZoomOut) { onZoom(1.25f) }
                        PlotAction(PlotIcons.ZoomIn, strings.plotZoomIn) { onZoom(0.8f) }
                        PlotAction(PlotIcons.Reset, strings.plotReset, onClick = onReset)
                        if (compact) {
                            PlotAction(PlotIcons.Pan, strings.plotPan, modifier = Modifier.semantics {
                                stateDescription = if (panOpen) strings.expanded else strings.collapsed
                            }) { panOpen = !panOpen }
                        } else {
                            PanActions(strings, onMove)
                        }
                    }
                    AnimatedVisibility(
                        visible = compact && panOpen,
                        enter = expandVertically(resize),
                        exit = shrinkVertically(resize),
                    ) {
                        Row(
                            Modifier.fillMaxWidth().overflowScroll(rememberScrollState()),
                            horizontalArrangement = Arrangement.SpaceEvenly,
                        ) { PanActions(strings, onMove) }
                    }
                }
            }
        }
    }
}

@Composable
private fun PanActions(strings: UiStrings, move: (Float, Float) -> Unit) {
    PlotAction(RustMathIcons.ArrowBack, strings.plotPanLeft) { move(-1f, 0f) }
    PlotAction(RustMathIcons.ArrowForward, strings.plotPanUp, rotation = -90f) { move(0f, -1f) }
    PlotAction(RustMathIcons.ArrowForward, strings.plotPanDown, rotation = 90f) { move(0f, 1f) }
    PlotAction(RustMathIcons.ArrowForward, strings.plotPanRight) { move(1f, 0f) }
}

@Composable
private fun PlotAction(
    icon: ImageVector,
    label: String,
    rotation: Float = 0f,
    modifier: Modifier = Modifier,
    onClick: () -> Unit,
) {
    val haptics = rememberFluidHaptics()
    IconButton(
        modifier = modifier.size(FluidSize.TouchTarget).pressBounce(),
        onClick = { haptics.tick(); onClick() },
    ) {
        Icon(icon, contentDescription = label, modifier = Modifier.size(FluidSize.IconMedium).rotate(rotation))
    }
}
