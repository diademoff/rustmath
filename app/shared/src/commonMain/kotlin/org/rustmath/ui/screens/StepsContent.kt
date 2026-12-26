package org.rustmath.ui.screens

import androidx.compose.animation.AnimatedContent
import androidx.compose.animation.SizeTransform
import androidx.compose.animation.core.VisibilityThreshold
import androidx.compose.animation.fadeIn
import androidx.compose.animation.fadeOut
import androidx.compose.animation.togetherWith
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
import androidx.compose.runtime.setValue
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.unit.Dp
import androidx.compose.ui.unit.IntSize
import org.rustmath.model.SolveResponse
import org.rustmath.model.StepCardDto
import org.rustmath.ui.MathScroll
import org.rustmath.ui.components.DomainLine
import org.rustmath.ui.i18n.UiStrings
import org.rustmath.ui.icons.RustMathIcons
import org.rustmath.ui.math.DisplayFormulaView
import org.rustmath.ui.motion.FluidMotion
import org.rustmath.ui.motion.LocalMotionScale
import org.rustmath.ui.plot.InteractivePlotCard
import org.rustmath.ui.plot.PlotNavigation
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
import org.rustmath.ui.theme.FluidSize
import org.rustmath.ui.theme.FluidSpacing
import org.rustmath.ui.theme.MathTextSize
import org.rustmath.ui.theme.StepMetrics
import org.rustmath.ui.theme.guidedEmphasis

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
    val plot = remember(response, safeIdx) { response.plotForMethod(safeIdx)?.let(::PlotNavigation) }
    var plotRequest by remember(response, safeIdx) { mutableIntStateOf(0) }
    var plotExpanded by remember(response, safeIdx) { mutableStateOf(true) }
    var scrollRequest by remember(response, safeIdx, rows) { mutableIntStateOf(0) }
    val listState = rememberLazyListState()
    val hasMethodStrip = methods.size > 1 || method.label.isNotBlank()
    val problem = response.problemDisplay?.takeIf { response.verify.passed }
    val headerOffset = (if (hasMethodStrip) 1 else 0) + (if (problem != null) 1 else 0)
    val extraBeforeFooter = (if (method.structuredSections.isNotEmpty()) 1 else 0) +
        (if (method.branches.isNotEmpty()) 1 else 0)
    val solutionItemIndex = headerOffset + rows.size + extraBeforeFooter
    fun showPlot(index: Int? = (walk().target as? ActiveSpineTarget.Step)?.index) {
        scrollRequest = 0
        plotRequest++
        if (index != null) onWalkChange(walk().openStep(index, rows))
        plotExpanded = true
    }

    fun navigateWalk(next: SpineWalkState) {
        scrollRequest++
        onWalkChange(next)
    }
    var clearance by remember(listState, expandAll) {
        mutableStateOf(if (expandAll) FluidSize.EdgeFade else StepMetrics.GuideClearance)
    }
    WalkScrollEffect(listState, walk().target, scrollRequest, headerOffset, solutionItemIndex, clearance, plotRequest)
    StepsScaffold(
        response, safeIdx, strings, onBack, onOpenInEditor, onCopySolution,
        onShowPlot = if (plot != null) ({ showPlot() }) else null,
    ) {
        SolutionList(
            listState, clearance, { clearance = it }, response, methods, safeIdx, hasMethodStrip, rows, expandAll, strings, walk, ::navigateWalk,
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
    clearance: Dp,
    onClearanceChange: (Dp) -> Unit,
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
    plot: PlotNavigation?,
    plotRequest: () -> Int,
    plotExpanded: () -> Boolean,
    showPlot: (Int?) -> Unit,
    onCollapsePlot: () -> Unit,
) {
    val method = methods[safeIdx]
    val plotSteps = plot?.linkedSteps.orEmpty()
    var expandAllSlides by remember(safeIdx) { mutableStateOf<Map<Int, Int>>(emptyMap()) }
    StepsList(listState, clearance) {
        solutionHeader(response, methods, safeIdx, strings, hasMethodStrip, rows.isNotEmpty(), expandAll, walk, onOpenPicker)
        guidedRows(
            rows, "${method.methodId}_step", strings, walk, navigateWalk,
            onCollapse = onCollapse, onOpenWhy = openWhy, onOpenDrilldown = onOpenDrilldown,
            expandAll = expandAll, expandedSlide = { expandAllSlides[it] ?: 0 },
            onExpandedSlide = { index, sub -> expandAllSlides = expandAllSlides + (index to sub) },
            plotAction = { index -> if (index in plotSteps) ({ showPlot(index) }) else null },
        )
        solutionSections(method, response, strings, expandAll, walk, openWhy, onOpenDrilldown)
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
        onClearanceChange = onClearanceChange,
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
            Column(Modifier.padding(horizontal = FluidSpacing.Screen, vertical = FluidSpacing.Small)) {
                MathScroll {
                    DisplayFormulaView(problem, MathTextSize.Preview, MaterialTheme.colorScheme.onSurface)
                }
                val spans = method.domainSpans.ifEmpty { response.domainSpans }
                val domain = method.domain.ifBlank { response.domain }
                DomainLine(domain, spans, strings)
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
    onOpenDrilldown: (StepDrilldownTarget) -> Unit,
) {
    if (method.structuredSections.isNotEmpty()) {
        item(key = "structured_sections", contentType = "structured_sections") {
            Box(modifier = Modifier.guidedEmphasis(!expandAll && walk().hasSpotlight()).padding(horizontal = FluidSpacing.Screen, vertical = FluidSpacing.Small)) {
                StructuredSectionsView(method.structuredSections, expandAll, strings = strings)
            }
        }
    }

    if (method.branches.isNotEmpty()) {
        item(key = "conditional_branches", contentType = "conditional_branches") {
            Box(modifier = Modifier.guidedEmphasis(!expandAll && walk().hasSpotlight()).padding(horizontal = FluidSpacing.Screen, vertical = FluidSpacing.Small)) {
                ConditionalBranchesView(
                    branches = method.branches,
                    strings = strings,
                    expandAllByDefault = expandAll,
                    theoryCards = response.theoryCards,
                    onOpenWhy = openWhy,
                    onOpenDrilldown = onOpenDrilldown,
                )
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
    plot: PlotNavigation,
    strings: UiStrings,
    activeStep: Int?,
    plotRequest: Int,
    stepCount: Int,
    plotExpanded: Boolean,
    onOpenStep: (Int) -> Unit,
    onCollapse: () -> Unit,
    onExpand: () -> Unit,
) {
    val scale = LocalMotionScale.current
    val fade = FluidMotion.NavFade.float(scale)
    val resize = FluidMotion.Morph.spec(scale, IntSize.VisibilityThreshold)
    AnimatedContent(
        targetState = plotExpanded,
        modifier = Modifier.padding(horizontal = FluidSpacing.Screen, vertical = FluidSpacing.Tight),
        transitionSpec = {
            (fadeIn(fade) togetherWith fadeOut(fade)).using(SizeTransform { _, _ -> resize })
        },
        label = "solution_plot",
    ) { expanded ->
        if (expanded) {
            InteractivePlotCard(
                navigation = plot,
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
                Text(strings.jumpToGraph, modifier = Modifier.padding(horizontal = FluidSpacing.Small))
            }
        }
    }
}
