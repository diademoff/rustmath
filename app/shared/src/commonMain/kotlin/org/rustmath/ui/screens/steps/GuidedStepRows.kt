package org.rustmath.ui.screens.steps

import androidx.compose.foundation.lazy.LazyListScope
import androidx.compose.foundation.lazy.LazyListState
import androidx.compose.foundation.lazy.items
import androidx.compose.runtime.Composable
import androidx.compose.runtime.LaunchedEffect
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.remember
import androidx.compose.runtime.rememberUpdatedState
import androidx.compose.ui.platform.LocalDensity
import androidx.compose.ui.unit.Dp
import org.rustmath.model.StepCardDto
import org.rustmath.ui.i18n.UiStrings
import org.rustmath.ui.motion.LocalMotionScale
import org.rustmath.ui.theme.FluidSpacing

@Composable
internal fun WalkScrollEffect(
    listState: LazyListState,
    target: ActiveSpineTarget,
    request: Int,
    headerOffset: Int,
    solutionIndex: Int,
    bottomReserve: Dp,
    plotRequest: Int = 0,
) {
    val toPlot = request == 0 && plotRequest != 0
    val index = when {
        toPlot -> solutionIndex + 1
        request == 0 -> return
        target is ActiveSpineTarget.Step -> headerOffset + target.index
        target == ActiveSpineTarget.Solution -> solutionIndex
        else -> return
    }
    val density = LocalDensity.current
    val motion = LocalMotionScale.current > 0f
    val completed = remember(listState, index, request, plotRequest) { mutableStateOf(false) }
    val reserve = rememberUpdatedState(bottomReserve)
    LaunchedEffect(completed, motion) {
        if (completed.value) return@LaunchedEffect
        val margin = with(density) { FluidSpacing.Small.roundToPx() }
        when {
            // Apply the new row content before the lazy list remeasures.
            !motion -> listState.requestScrollToItem(index, if (toPlot) 0 else -margin)
            toPlot -> listState.animateScrollToItem(index)
            else -> listState.ensureItemComfortablyVisible(index, with(density) { reserve.value.roundToPx() }, margin)
        }
        completed.value = true
    }
}

internal fun LazyListScope.guidedRows(
    rows: List<VerticalStepRowModel>,
    keyPrefix: String,
    strings: UiStrings,
    walk: () -> SpineWalkState,
    onNavigate: (SpineWalkState) -> Unit,
    onCollapse: () -> Unit,
    onOpenWhy: (StepCardDto) -> Unit,
    onOpenDrilldown: (StepDrilldownTarget) -> Unit,
    expandAll: Boolean = false,
    expandedSlide: (Int) -> Int = { 0 },
    onExpandedSlide: (Int, Int) -> Unit = { _, _ -> },
    plotAction: (Int) -> (() -> Unit)? = { null },
) {
    items(rows, key = { "${keyPrefix}_${it.index}" }, contentType = { "step_row" }) { row ->
        val expanded = expandAll || walk().isStepExpanded(row.index)
        val slideIndex = if (expandAll) {
            expandedSlide(row.index).coerceIn(0, row.slides.lastIndex.coerceAtLeast(0))
        } else {
            walk().activeSubstepFor(row.index, row.slides.size)
        }
        VerticalStepRow(
            row = row,
            isExpanded = expanded,
            isDimmed = !expandAll && walk().hasSpotlight() && !expanded,
            activeSlideIndex = slideIndex,
            hasNextMainStep = row.index < rows.lastIndex,
            showCloseButton = !expandAll,
            strings = strings,
            onExpand = { onNavigate(walk().openStep(row.index, rows)) },
            onCollapse = onCollapse,
            onSelectSlide = { sub ->
                if (expandAll) onExpandedSlide(row.index, sub)
                else onNavigate(walk().selectSubstep(row.index, sub, rows))
            },
            onAdvancePastLastSlide = { if (!expandAll) onNavigate(walk().advance(rows)) },
            onOpenWhy = onOpenWhy,
            onOpenDrilldown = onOpenDrilldown,
            onShowPlot = plotAction(row.index),
        )
    }
}
