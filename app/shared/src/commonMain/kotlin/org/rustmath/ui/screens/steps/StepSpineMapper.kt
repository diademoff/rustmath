package org.rustmath.ui.screens.steps

import org.rustmath.model.CalcLineDto
import org.rustmath.model.DisplayNodeDto
import org.rustmath.model.DisplayNodeKindDto
import org.rustmath.model.DomainGuardItemDto
import org.rustmath.model.RelOpDto
import org.rustmath.model.RootCheckItemDto
import org.rustmath.model.SignChartDto
import org.rustmath.model.StepCardDto
import org.rustmath.model.StepDetailDto
import org.rustmath.model.SubProofDto
import org.rustmath.model.TextSpanDto
import org.rustmath.model.TheoryCardDto
import org.rustmath.ui.screens.hasSubstantiveWhy

/** Maximum inline calculation lines rendered directly inside an expanded transition band. */
private const val MAX_INLINE_CALC_LINES = 6

/** Full-width third-level drill-down destination opened by the "Explain how" button. */
internal sealed interface StepDrilldownTarget {
    val titleSpans: List<TextSpanDto>
    val fallbackTitle: String

    data class SubProofTarget(
        override val titleSpans: List<TextSpanDto>,
        override val fallbackTitle: String,
        val proof: SubProofDto,
    ) : StepDrilldownTarget

    data class CaseSplitTarget(
        override val titleSpans: List<TextSpanDto>,
        override val fallbackTitle: String,
        val detail: StepDetailDto.CaseSplit,
    ) : StepDrilldownTarget

    data class CalculationsTarget(
        override val titleSpans: List<TextSpanDto>,
        override val fallbackTitle: String,
        val lines: List<CalcLineDto>,
    ) : StepDrilldownTarget

    data class NestedStepsTarget(
        override val titleSpans: List<TextSpanDto>,
        override val fallbackTitle: String,
        val steps: List<StepCardDto>,
    ) : StepDrilldownTarget
}

/** Inline structured figure attached directly inside an expanded step transition. */
internal sealed interface InlineStepFigure {
    data class Calculations(val lines: List<CalcLineDto>) : InlineStepFigure
    data class DomainGuards(val items: List<DomainGuardItemDto>) : InlineStepFigure
    data class RootChecks(val checks: List<RootCheckItemDto>) : InlineStepFigure
    data class SignChart(val chart: SignChartDto) : InlineStepFigure
}

/** One before -> explanation -> after slide inside an expanded vertical step row. */
internal data class StepSlide(
    val sourceStep: StepCardDto,
    val beforeDisplay: DisplayNodeDto?,
    val beforeText: String,
    val afterDisplay: DisplayNodeDto?,
    val afterText: String,
    val isConclusion: Boolean,
    val descriptionSpans: List<TextSpanDto>,
    val descriptionText: String,
    val summarySpans: List<TextSpanDto>,
    val confidence: String,
    val confidenceLabel: String,
    val whyStep: StepCardDto?,
    val inlineFigure: InlineStepFigure? = null,
    val drilldown: StepDrilldownTarget? = null,
)

/** One flat row on the vertical derivation spine. */
internal data class VerticalStepRowModel(
    val index: Int,
    val step: StepCardDto,
    val isInitialProblem: Boolean,
    val collapsedDisplay: DisplayNodeDto?,
    val collapsedText: String,
    val collapsedSummarySpans: List<TextSpanDto>,
    val collapsedDescriptionSpans: List<TextSpanDto>,
    val collapsedDescriptionText: String,
    val slides: List<StepSlide>,
) {
    val isExpandable: Boolean
        get() = slides.isNotEmpty()
}

/** Active spotlight target along the vertical derivation spine. */
internal sealed interface ActiveSpineTarget {
    data object None : ActiveSpineTarget
    data class Step(val index: Int) : ActiveSpineTarget
    data object Solution : ActiveSpineTarget
}

/** Visual mode of the floating bottom guided walkthrough controls. */
internal enum class GuideControlsMode {
    HIDDEN,
    INITIAL,
    WALKING,
    AT_SOLUTION,
}

/** Immutable guided-walk state across steps, substeps, and the final solution footer. */
internal data class SpineWalkState(
    val target: ActiveSpineTarget = ActiveSpineTarget.None,
    val substep: Int = 0,
) {
    fun isStepExpanded(stepIndex: Int): Boolean =
        target is ActiveSpineTarget.Step && target.index == stepIndex

    fun isSolutionFocused(): Boolean = target is ActiveSpineTarget.Solution

    fun hasSpotlight(): Boolean = target !is ActiveSpineTarget.None

    fun activeSubstepFor(stepIndex: Int, slideCount: Int): Int {
        if (!isStepExpanded(stepIndex) || slideCount <= 0) return 0
        return substep.coerceIn(0, slideCount - 1)
    }

    fun openStep(stepIndex: Int, rows: List<VerticalStepRowModel>): SpineWalkState {
        if (stepIndex !in rows.indices || isStepExpanded(stepIndex)) return this
        return SpineWalkState(target = ActiveSpineTarget.Step(stepIndex), substep = 0)
    }

    fun selectSubstep(stepIndex: Int, nextSubstep: Int, rows: List<VerticalStepRowModel>): SpineWalkState {
        if (stepIndex !in rows.indices) return this
        val maxSub = rows[stepIndex].slides.lastIndex.coerceAtLeast(0)
        return SpineWalkState(
            target = ActiveSpineTarget.Step(stepIndex),
            substep = nextSubstep.coerceIn(0, maxSub),
        )
    }

    fun collapse(): SpineWalkState = SpineWalkState(ActiveSpineTarget.None, 0)

    fun advance(rows: List<VerticalStepRowModel>): SpineWalkState = when (val cur = target) {
        ActiveSpineTarget.None ->
            if (rows.isNotEmpty()) SpineWalkState(ActiveSpineTarget.Step(0), 0)
            else SpineWalkState(ActiveSpineTarget.Solution, 0)

        is ActiveSpineTarget.Step -> {
            val row = rows.getOrNull(cur.index)
            val lastSub = (row?.slides?.lastIndex ?: 0).coerceAtLeast(0)
            when {
                substep < lastSub -> copy(substep = substep + 1)
                cur.index < rows.lastIndex -> SpineWalkState(ActiveSpineTarget.Step(cur.index + 1), 0)
                else -> SpineWalkState(ActiveSpineTarget.Solution, 0)
            }
        }

        ActiveSpineTarget.Solution -> this
    }

    fun retreat(rows: List<VerticalStepRowModel>): SpineWalkState = when (val cur = target) {
        ActiveSpineTarget.None -> this
        ActiveSpineTarget.Solution ->
            if (rows.isNotEmpty()) {
                val lastIdx = rows.lastIndex
                val lastSub = rows[lastIdx].slides.lastIndex.coerceAtLeast(0)
                SpineWalkState(ActiveSpineTarget.Step(lastIdx), lastSub)
            } else {
                collapse()
            }

        is ActiveSpineTarget.Step -> when {
            substep > 0 -> copy(substep = substep - 1)
            cur.index > 0 -> {
                val prevIdx = cur.index - 1
                val prevLastSub = rows[prevIdx].slides.lastIndex.coerceAtLeast(0)
                SpineWalkState(ActiveSpineTarget.Step(prevIdx), prevLastSub)
            }
            else -> collapse()
        }
    }

    fun guideMode(rows: List<VerticalStepRowModel>, expandAll: Boolean): GuideControlsMode {
        if (expandAll || rows.isEmpty()) return GuideControlsMode.HIDDEN
        return when (target) {
            ActiveSpineTarget.None -> GuideControlsMode.INITIAL
            is ActiveSpineTarget.Step -> GuideControlsMode.WALKING
            ActiveSpineTarget.Solution -> GuideControlsMode.AT_SOLUTION
        }
    }

    companion object {
        /** Opens directly on Step 1 when guided mode has steps, or un-dimmed in expand-all mode. */
        fun initial(rows: List<VerticalStepRowModel>, expandAll: Boolean): SpineWalkState =
            if (!expandAll && rows.isNotEmpty()) {
                SpineWalkState(target = ActiveSpineTarget.Step(0), substep = 0)
            } else {
                SpineWalkState(target = ActiveSpineTarget.None, substep = 0)
            }
    }
}

/** Projects verified [StepCardDto] items into flat vertical derivation spine rows. */
internal object StepSpineMapper {
    fun buildRows(
        steps: List<StepCardDto>,
        theoryCards: Map<String, TheoryCardDto>? = null,
    ): List<VerticalStepRowModel> =
        steps.mapIndexed { idx, step -> mapStepRow(idx, step, theoryCards) }

    private fun mapStepRow(
        index: Int,
        step: StepCardDto,
        theoryCards: Map<String, TheoryCardDto>?,
    ): VerticalStepRowModel {
        val isConclusion = step.kind == "conclusion"
        val unchangedEquation =
            (step.beforeDisplay != null && step.beforeDisplay == step.afterDisplay) ||
                (step.before.isNotBlank() && step.before == step.after)
        val promoteSummaryInSpine =
            index > 0 && isConclusion && unchangedEquation && step.summarySpans.isNotEmpty()
        val collapsedDisplay = if (promoteSummaryInSpine) null else (step.beforeDisplay ?: step.afterDisplay)
        val collapsedText = if (promoteSummaryInSpine) "" else step.before.ifBlank { step.after }
        val slides = buildSlides(step, theoryCards)
        return VerticalStepRowModel(
            index = index,
            step = step,
            isInitialProblem = index == 0,
            collapsedDisplay = collapsedDisplay,
            collapsedText = collapsedText,
            collapsedSummarySpans = if (isConclusion) step.summarySpans else emptyList(),
            collapsedDescriptionSpans = step.titleSpans,
            collapsedDescriptionText = step.text,
            slides = slides,
        )
    }

    private fun buildSlides(
        step: StepCardDto,
        theoryCards: Map<String, TheoryCardDto>?,
    ): List<StepSlide> {
        if (step.substeps.isEmpty()) {
            return listOf(slideFromStep(step, parentFallback = null, theoryCards = theoryCards))
        }
        val parentDetail = step.detail
        val parentFigure = inlineFigureFor(parentDetail)
        val parentDrilldown = drilldownFor(step.titleSpans, step.text, parentDetail, emptyList())
        return step.substeps.mapIndexed { subIdx, sub ->
            val base = slideFromStep(sub, parentFallback = step, theoryCards = theoryCards)
            if (subIdx == 0) {
                base.copy(
                    inlineFigure = base.inlineFigure ?: parentFigure,
                    drilldown = base.drilldown ?: parentDrilldown,
                )
            } else {
                base
            }
        }
    }

    private fun slideFromStep(
        step: StepCardDto,
        parentFallback: StepCardDto?,
        theoryCards: Map<String, TheoryCardDto>?,
    ): StepSlide {
        fun eligibleWhy(candidate: StepCardDto): Boolean =
            if (theoryCards != null) hasSubstantiveWhy(candidate, theoryCards) else (candidate.whyId != null || candidate.why != null)

        val ownWhy = step.takeIf(::eligibleWhy)
        val fallbackWhy = parentFallback?.takeIf { it.ruleId == step.ruleId && eligibleWhy(it) }
        val inlineFigure = inlineFigureFor(step.detail)
        val drilldown = drilldownFor(step.titleSpans, step.text, step.detail, step.substeps)
        return StepSlide(
            sourceStep = step,
            beforeDisplay = step.beforeDisplay ?: parentFallback?.beforeDisplay,
            beforeText = step.before.ifBlank { parentFallback?.before.orEmpty() },
            afterDisplay = step.afterDisplay,
            afterText = step.after,
            isConclusion = step.kind == "conclusion",
            descriptionSpans = step.titleSpans,
            descriptionText = step.text,
            summarySpans = if (repeatsInlineResults(step.summarySpans, inlineFigure)) emptyList() else step.summarySpans,
            confidence = step.confidence,
            confidenceLabel = step.confidenceLabel,
            whyStep = ownWhy ?: fallbackWhy,
            inlineFigure = inlineFigure,
            drilldown = drilldown,
        )
    }

    private fun repeatsInlineResults(summary: List<TextSpanDto>, figure: InlineStepFigure?): Boolean {
        val lines = (figure as? InlineStepFigure.Calculations)?.lines ?: return false
        if (summary.size != 2 * lines.size - 1) return false
        return lines.indices.all { i ->
            val equation = (summary[2 * i] as? TextSpanDto.Math)?.display?.node as? DisplayNodeKindDto.Rel
            equation?.op == RelOpDto.EQ &&
                equation.left == lines[i].lhs && equation.right == lines[i].chain.lastOrNull() &&
                (i == 0 || summary[2 * i - 1] == TextSpanDto.Text(", "))
        }
    }

    private fun inlineFigureFor(detail: StepDetailDto?): InlineStepFigure? = when (detail) {
        is StepDetailDto.Calculations ->
            detail.lines.takeIf { it.isNotEmpty() && it.size <= MAX_INLINE_CALC_LINES }
                ?.let { InlineStepFigure.Calculations(it) }
        is StepDetailDto.DomainGuards ->
            detail.items.takeIf { it.isNotEmpty() }?.let { InlineStepFigure.DomainGuards(it) }
        is StepDetailDto.RootChecks ->
            detail.checks.takeIf { it.isNotEmpty() }?.let { InlineStepFigure.RootChecks(it) }
        is StepDetailDto.SignChart -> InlineStepFigure.SignChart(detail.chart)
        is StepDetailDto.SubProof, is StepDetailDto.CaseSplit, null -> null
    }

    private fun drilldownFor(
        titleSpans: List<TextSpanDto>,
        fallbackTitle: String,
        detail: StepDetailDto?,
        nestedSubsteps: List<StepCardDto>,
    ): StepDrilldownTarget? = when (detail) {
        is StepDetailDto.SubProof -> StepDrilldownTarget.SubProofTarget(titleSpans, fallbackTitle, detail.proof)
        is StepDetailDto.CaseSplit -> StepDrilldownTarget.CaseSplitTarget(titleSpans, fallbackTitle, detail)
        is StepDetailDto.Calculations ->
            detail.lines.takeIf { it.size > MAX_INLINE_CALC_LINES }
                ?.let { StepDrilldownTarget.CalculationsTarget(titleSpans, fallbackTitle, it) }
        else -> nestedSubsteps.takeIf { it.isNotEmpty() }
            ?.let { StepDrilldownTarget.NestedStepsTarget(titleSpans, fallbackTitle, it) }
    }
}
