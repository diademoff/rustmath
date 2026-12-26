package org.rustmath.ui.screens

import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.BoxScope
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.lazy.LazyListScope
import androidx.compose.foundation.lazy.LazyListState
import androidx.compose.foundation.lazy.rememberLazyListState
import androidx.compose.material3.Icon
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Text
import androidx.compose.material3.TextButton
import androidx.compose.runtime.Composable
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableIntStateOf
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.remember
import androidx.compose.runtime.rememberCoroutineScope
import androidx.compose.runtime.setValue
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.draw.alpha
import androidx.compose.ui.unit.dp
import androidx.compose.ui.unit.sp
import kotlinx.coroutines.launch
import org.rustmath.model.PlotDataDto
import org.rustmath.model.SolveResponse
import org.rustmath.model.StepCardDto
import org.rustmath.model.TextSpanDto
import org.rustmath.ui.MathScroll
import org.rustmath.ui.i18n.UiStrings
import org.rustmath.ui.icons.RustMathIcons
import org.rustmath.ui.math.DisplayFormulaView
import org.rustmath.ui.math.TextSpansView
import org.rustmath.ui.motion.LocalMotionScale
import org.rustmath.ui.plot.InteractivePlotCard
import org.rustmath.ui.plot.linkedSteps
import org.rustmath.ui.screens.steps.ActiveSpineTarget
import org.rustmath.ui.screens.steps.MethodOption
import org.rustmath.ui.screens.steps.MethodStripRow
import org.rustmath.ui.screens.steps.SolutionFooterRow
import org.rustmath.ui.screens.steps.SpineWalkState
import org.rustmath.ui.screens.steps.StepDrilldownTarget
import org.rustmath.ui.screens.steps.StepGuideControls
import org.rustmath.ui.screens.steps.VerticalStepRowModel
import org.rustmath.ui.screens.steps.WalkScrollEffect
import org.rustmath.ui.screens.steps.guidedRows
import org.rustmath.ui.screens.steps.plotForMethod

@Composable
internal fun StepsContent(
    response: SolveResponse,
    methods: List<MethodOption>,
    safeIdx: Int,
    rows: List<VerticalStepRowModel>,
    expandAll: Boolean,
    strings: UiStrings,
    onBack: () -> Unit,
    onOpenInEditor: ((String) -> Unit)?,
    onCopySolution: (String) -> Unit,
    walk: () -> SpineWalkState,
    onWalkChange: (SpineWalkState) -> Unit,
    onOpenPicker: () -> Unit,
    openWhy: (StepCardDto) -> Unit,
    onOpenDrilldown: (StepDrilldownTarget) -> Unit,
) {
    val method = methods[safeIdx]
    val plot = remember(response, safeIdx) { response.plotForMethod(safeIdx) }
    var plotRequest by remember(response, safeIdx) { mutableIntStateOf(0) }
    var plotExpanded by remember(response, safeIdx) { mutableStateOf(true) }
    var scrollRequest by remember(safeIdx, rows) { mutableIntStateOf(0) }
    val listState = rememberLazyListState()
    val scope = rememberCoroutineScope()
    val hasMethodStrip = methods.size > 1 || method.label.isNotBlank()
    val problem = response.problemDisplay?.takeIf { response.verify.passed }
    val headerOffset = (if (hasMethodStrip) 1 else 0) + (if (problem != null) 1 else 0)
    val extraBeforeFooter = (if (method.structuredSections.isNotEmpty()) 1 else 0) +
        (if (method.branches.isNotEmpty()) 1 else 0)
    val solutionItemIndex = headerOffset + rows.size + extraBeforeFooter
    val plotItemIndex = solutionItemIndex + 1
    val motion = LocalMotionScale.current > 0f
    fun showPlot(index: Int? = (walk().target as? ActiveSpineTarget.Step)?.index) {
        scrollRequest = 0
        plotRequest++
        if (index != null) onWalkChange(walk().openStep(index, rows))
        plotExpanded = true
        if (motion) scope.launch { listState.animateScrollToItem(plotItemIndex) }
        else listState.requestScrollToItem(plotItemIndex)
    }

    fun navigateWalk(next: SpineWalkState) {
        scrollRequest++
        onWalkChange(next)
    }
    WalkScrollEffect(listState, walk().target, scrollRequest, headerOffset, solutionItemIndex, 112.dp)
    StepsScaffold(
        response, safeIdx, strings, onBack, onOpenInEditor, onCopySolution,
        onShowPlot = if (plot != null) ({ showPlot() }) else null,
    ) {
        SolutionList(
            listState, response, methods, safeIdx, hasMethodStrip, rows, expandAll, strings, walk, ::navigateWalk,
            onCollapse = { onWalkChange(walk().collapse()) },
            onOpenPicker = onOpenPicker, openWhy = openWhy, onOpenDrilldown = onOpenDrilldown,
            plot = plot, plotRequest = { plotRequest }, plotExpanded = { plotExpanded },
            showPlot = ::showPlot, onCollapsePlot = { plotExpanded = false },
        )
    }
}

@Composable
private fun BoxScope.SolutionList(
    listState: LazyListState,
    response: SolveResponse,
    methods: List<MethodOption>,
    safeIdx: Int,
    hasMethodStrip: Boolean,
    rows: List<VerticalStepRowModel>,
    expandAll: Boolean,
    strings: UiStrings,
    walk: () -> SpineWalkState,
    navigateWalk: (SpineWalkState) -> Unit,
    onCollapse: () -> Unit,
    onOpenPicker: () -> Unit,
    openWhy: (StepCardDto) -> Unit,
    onOpenDrilldown: (StepDrilldownTarget) -> Unit,
    plot: PlotDataDto?,
    plotRequest: () -> Int,
    plotExpanded: () -> Boolean,
    showPlot: (Int?) -> Unit,
    onCollapsePlot: () -> Unit,
) {
    val method = methods[safeIdx]
    val plotSteps = remember(plot) { plot?.linkedSteps().orEmpty() }
    var expandAllSlides by remember(safeIdx) { mutableStateOf<Map<Int, Int>>(emptyMap()) }
    StepsList(listState) {
        solutionHeader(response, methods, safeIdx, strings, hasMethodStrip, rows.isNotEmpty(), expandAll, walk, onOpenPicker)
        guidedRows(
            rows, "${method.methodId}_step", strings, walk, navigateWalk,
            onCollapse = onCollapse, onOpenWhy = openWhy, onOpenDrilldown = onOpenDrilldown,
            expandAll = expandAll, expandedSlide = { expandAllSlides[it] ?: 0 },
            onExpandedSlide = { index, sub -> expandAllSlides = expandAllSlides + (index to sub) },
            plotAction = { index -> if (index in plotSteps) ({ showPlot(index) }) else null },
        )
        solutionSections(method, response, strings, expandAll, walk, openWhy)
        solutionFooter(method, response, strings, expandAll, walk, navigateWalk, onCollapse)
        if (plot != null) {
            item(key = "interactive_plot_${safeIdx}_${response.problem}", contentType = "interactive_plot") {
                val activeStep = (walk().target as? ActiveSpineTarget.Step)?.index
                SolutionPlot(
                    plot, strings, activeStep, plotRequest(), rows.size, plotExpanded(),
                    onOpenStep = { navigateWalk(walk().openStep(it, rows)) },
                    onCollapse = onCollapsePlot, onExpand = { showPlot(activeStep) },
                )
            }
        }
    }
    StepGuideControls(
        mode = walk().guideMode(rows, expandAll),
        strings = strings,
        onPrevious = { navigateWalk(walk().retreat(rows)) },
        onNext = { navigateWalk(walk().advance(rows)) },
        modifier = Modifier.align(Alignment.BottomCenter),
    )
}

private fun LazyListScope.solutionHeader(
    response: SolveResponse,
    methods: List<MethodOption>,
    safeIdx: Int,
    strings: UiStrings,
    hasMethodStrip: Boolean,
    hasRows: Boolean,
    expandAll: Boolean,
    walk: () -> SpineWalkState,
    onOpenPicker: () -> Unit,
) {
    val method = methods[safeIdx]
    val problem = response.problemDisplay?.takeIf { response.verify.passed }
    if (problem != null) {
        item(key = "problem") {
            Column(Modifier.padding(horizontal = 16.dp, vertical = 8.dp)) {
                MathScroll {
                    DisplayFormulaView(problem, 22.sp, MaterialTheme.colorScheme.onSurface)
                }
                val spans = method.domainSpans.ifEmpty { response.domainSpans }
                val domain = method.domain.ifBlank { response.domain }
                if (spans.isNotEmpty()) {
                    TextSpansView(
                        spans = listOf(TextSpanDto.Text("${strings.domainLabel}: ")) + spans,
                        textStyle = MaterialTheme.typography.bodySmall,
                        mathFontSize = 14.sp,
                        textColor = MaterialTheme.colorScheme.onSurfaceVariant,
                        showDiffHighlights = false,
                    )
                } else if (domain.isNotBlank()) {
                    Text("${strings.domainLabel}: $domain", style = MaterialTheme.typography.bodySmall)
                }
            }
        }
    }
    if (hasMethodStrip) {
        item(key = "method_strip", contentType = "method_strip") {
            val firstRowElevated = hasRows && (expandAll || walk().isStepExpanded(0))
            MethodStripRow(
                methodLabel = method.label,
                methodCount = methods.size,
                selectedIndex = safeIdx,
                strings = strings,
                showBottomDivider = !firstRowElevated,
                onOpenPicker = onOpenPicker,
            )
        }
    }
}

private fun LazyListScope.solutionSections(
    method: MethodOption,
    response: SolveResponse,
    strings: UiStrings,
    expandAll: Boolean,
    walk: () -> SpineWalkState,
    openWhy: (StepCardDto) -> Unit,
) {
    if (method.structuredSections.isNotEmpty()) {
        item(key = "structured_sections", contentType = "structured_sections") {
            val sectionAlpha = if (!expandAll && walk().hasSpotlight()) 0.38f else 1f
            Box(modifier = Modifier.alpha(sectionAlpha).padding(horizontal = 12.dp, vertical = 8.dp)) {
                StructuredSectionsView(method.structuredSections, expandAll)
            }
        }
    }

    if (method.branches.isNotEmpty()) {
        item(key = "conditional_branches", contentType = "conditional_branches") {
            val branchAlpha = if (!expandAll && walk().hasSpotlight()) 0.38f else 1f
            Box(modifier = Modifier.alpha(branchAlpha).padding(horizontal = 12.dp, vertical = 8.dp)) {
                ConditionalBranchesView(
                    branches = method.branches,
                    strings = strings,
                    expandAllByDefault = expandAll,
                    theoryCards = response.theoryCards,
                ) { openWhy(it) }
            }
        }
    }
}

private fun LazyListScope.solutionFooter(
    method: MethodOption,
    response: SolveResponse,
    strings: UiStrings,
    expandAll: Boolean,
    walk: () -> SpineWalkState,
    navigateWalk: (SpineWalkState) -> Unit,
    onCollapse: () -> Unit,
) {
    item(key = "solution_footer", contentType = "solution_footer") {
        val focused = !expandAll && walk().isSolutionFocused()
        SolutionFooterRow(
            answer = method.answer,
            answerSpans = method.answerSpans,
            alternativeForms = method.alternativeForms,
            alternativeFormSpans = method.alternativeFormSpans,
            domain = method.domain.ifBlank { response.domain },
            domainSpans = method.domainSpans.ifEmpty { response.domainSpans },
            verified = method.verified,
            confidence = method.confidence.ifBlank { response.verify.overallConfidence },
            confidenceLabel = method.confidenceLabel,
            verifiedStepCount = method.steps.size.coerceAtLeast(
                if (method.methodId == response.methodId) response.verify.stepCount else 0,
            ),
            isSpotlighted = focused,
            isDimmed = !expandAll && walk().hasSpotlight() && !focused,
            strings = strings,
            onClick = { if (!expandAll) navigateWalk(SpineWalkState(ActiveSpineTarget.Solution, 0)) },
            onDismissSpotlight = onCollapse,
        )
    }
}

@Composable
private fun SolutionPlot(
    plot: PlotDataDto,
    strings: UiStrings,
    activeStep: Int?,
    plotRequest: Int,
    stepCount: Int,
    plotExpanded: Boolean,
    onOpenStep: (Int) -> Unit,
    onCollapse: () -> Unit,
    onExpand: () -> Unit,
) {
    Box(modifier = Modifier.padding(horizontal = 12.dp, vertical = 4.dp)) {
        if (plotExpanded) {
            InteractivePlotCard(
                plot = plot,
                strings = strings,
                activeStep = activeStep,
                focusRequest = plotRequest,
                stepCount = stepCount,
                onOpenStep = onOpenStep,
                onCollapse = onCollapse,
            )
        } else {
            TextButton(onClick = onExpand) {
                Icon(RustMathIcons.Graph, contentDescription = null)
                Text(strings.jumpToGraph, modifier = Modifier.padding(horizontal = 8.dp))
            }
        }
    }
}
