package org.rustmath.ui.screens.steps

import org.rustmath.model.AtomKindDto
import org.rustmath.model.CalcLineDto
import org.rustmath.model.CaseItemDto
import org.rustmath.model.DisplayNodeDto
import org.rustmath.model.DisplayNodeKindDto
import org.rustmath.model.DomainGuardItemDto
import org.rustmath.model.EndpointDto
import org.rustmath.model.RelOpDto
import org.rustmath.model.RootCheckItemDto
import org.rustmath.model.RootVerdictDto
import org.rustmath.model.SignChartDto
import org.rustmath.model.SignIntervalDto
import org.rustmath.model.SignValueDto
import org.rustmath.model.StepCardDto
import org.rustmath.model.StepDetailDto
import org.rustmath.model.SubProofDto
import org.rustmath.model.TextSpanDto
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

/** Pure unit tests for [StepSpineMapper] and [SpineWalkState]. */
class StepSpineMapperTest {
    private fun sym(name: String) = DisplayNodeDto(DisplayNodeKindDto.Atom(AtomKindDto.SYMBOL, name))

    private fun num(text: String) = DisplayNodeDto(DisplayNodeKindDto.Atom(AtomKindDto.NUMBER, text))

    @Test
    fun buildRowsMarksInitialProblemAndFallsBackWhenBeforeMissing() {
        val steps = listOf(
            StepCardDto(
                index = 0,
                text = "Factor the quadratic",
                before = "x^2 - 5x + 6 = 0",
                after = "(x - 3)(x - 2) = 0",
                beforeDisplay = sym("p0"),
                afterDisplay = sym("p1"),
            ),
            StepCardDto(
                index = 1,
                kind = "conclusion",
                text = "State the solution set",
                after = "x = 2, x = 3",
                afterDisplay = sym("ans"),
                summarySpans = listOf(TextSpanDto.Text("x = 2 or x = 3")),
            ),
        )

        val rows = StepSpineMapper.buildRows(steps)
        assertEquals(2, rows.size)
        assertTrue(rows[0].isInitialProblem)
        assertEquals(sym("p0"), rows[0].collapsedDisplay)
        assertTrue(rows[0].collapsedSummarySpans.isEmpty())

        assertFalse(rows[1].isInitialProblem)
        assertEquals(sym("ans"), rows[1].collapsedDisplay)
        assertEquals("x = 2, x = 3", rows[1].collapsedText)
        assertEquals(1, rows[1].collapsedSummarySpans.size)
        assertTrue(rows[1].slides.single().isConclusion)
    }

    @Test
    fun buildRowsMapsSubstepsAndInheritsParentDetailAndWhyOnFirstSlide() {
        val proof = SubProofDto(
            problemDisplay = sym("D"),
            methodLabel = "Discriminant",
            steps = listOf(StepCardDto(index = 0, text = "Compute D", afterDisplay = num("1"))),
        )
        val parent = StepCardDto(
            index = 0,
            text = "Split the middle term",
            before = "x^2 - 5x + 6 = 0",
            beforeDisplay = sym("orig"),
            whyId = "factor_rule",
            detail = StepDetailDto.SubProof(proof),
            substeps = listOf(
                StepCardDto(index = 0, text = "Rewrite -5x as -3x - 2x", afterDisplay = sym("s1")),
                StepCardDto(index = 1, text = "Group terms", beforeDisplay = sym("s1"), afterDisplay = sym("s2"), whyId = "group_rule"),
            ),
        )

        val row = StepSpineMapper.buildRows(listOf(parent)).single()
        assertEquals(2, row.slides.size)

        val first = row.slides[0]
        assertEquals(sym("orig"), first.beforeDisplay)
        assertEquals("factor_rule", first.whyStep?.whyId)
        assertIs<StepDrilldownTarget.SubProofTarget>(first.drilldown)

        val second = row.slides[1]
        assertEquals(sym("s1"), second.beforeDisplay)
        assertEquals("group_rule", second.whyStep?.whyId)
        assertNull(second.drilldown)
    }

    @Test
    fun expandedCalculationsShowEachResultOnceAndKeepDistinctConclusions() {
        val lines = listOf("a", "b").mapIndexed { i, name ->
            CalcLineDto(lhs = sym(name), chain = listOf(num((i + 1).toString())))
        }
        fun equality(i: Int) = TextSpanDto.Math(
            DisplayNodeDto(DisplayNodeKindDto.Rel(RelOpDto.EQ, lines[i].lhs!!, lines[i].chain.last())),
        )
        val summary = listOf(equality(0), TextSpanDto.Text(", "), equality(1))
        val step = StepCardDto(
            index = 0,
            kind = "conclusion",
            text = "Coefficients",
            summarySpans = summary,
            detail = StepDetailDto.Calculations(lines),
        )
        val row = StepSpineMapper.buildRows(listOf(step)).single()
        assertEquals(summary, row.collapsedSummarySpans)
        assertIs<InlineStepFigure.Calculations>(row.slides.single().inlineFigure)
        assertTrue(row.slides.single().summarySpans.isEmpty())
        val distinct = summary + TextSpanDto.Text(" > 0")
        val longCalculation = StepDetailDto.Calculations(List(4) { lines }.flatten())
        val steps = listOf(step.copy(summarySpans = distinct), step.copy(detail = longCalculation))
        val expanded = StepSpineMapper.buildRows(steps).map { it.slides.single() }
        assertEquals(distinct, expanded[0].summarySpans)
        assertEquals(summary, expanded[1].summarySpans)
    }

    @Test
    fun inlineFiguresAndDrilldownThresholdsFollowDesignRules() {
        val twoCalc = StepCardDto(
            index = 0,
            text = "Short calculation",
            detail = StepDetailDto.Calculations(
                lines = listOf(
                    CalcLineDto(lhs = sym("a"), formula = num("1")),
                    CalcLineDto(lhs = sym("b"), formula = num("2")),
                ),
            ),
        )
        val longCalc = StepCardDto(
            index = 1,
            text = "Long calculation",
            detail = StepDetailDto.Calculations(
                lines = listOf(
                    CalcLineDto(lhs = sym("a"), formula = num("1")),
                    CalcLineDto(lhs = sym("b"), formula = num("2")),
                    CalcLineDto(lhs = sym("c"), formula = num("3")),
                    CalcLineDto(lhs = sym("d"), formula = num("4")),
                    CalcLineDto(lhs = sym("e"), formula = num("5")),
                    CalcLineDto(lhs = sym("f"), formula = num("6")),
                    CalcLineDto(lhs = sym("g"), formula = num("7")),
                ),
            ),
        )
        val guards = StepCardDto(
            index = 2,
            text = "Check domain",
            detail = StepDetailDto.DomainGuards(listOf(DomainGuardItemDto(constraint = sym("x")))),
        )
        val checks = StepCardDto(
            index = 3,
            text = "Verify candidates",
            detail = StepDetailDto.RootChecks(
                listOf(RootCheckItemDto(candidate = num("2"), verdict = RootVerdictDto.VALID)),
            ),
        )
        val signChart = StepCardDto(
            index = 4,
            text = "Inspect sign chart",
            detail = StepDetailDto.SignChart(
                SignChartDto(
                    variable = "x",
                    intervals = listOf(
                        SignIntervalDto(EndpointDto.NegInf, EndpointDto.PosInf, sign = SignValueDto.POS),
                    ),
                ),
            ),
        )
        val caseSplit = StepCardDto(
            index = 5,
            text = "Consider cases",
            detail = StepDetailDto.CaseSplit(items = listOf(CaseItemDto.ConditionalLeaf(0))),
        )
        val nested = StepCardDto(
            index = 6,
            text = "Nested parent",
            substeps = listOf(
                StepCardDto(
                    index = 0,
                    text = "Level 2",
                    substeps = listOf(StepCardDto(index = 0, text = "Level 3", afterDisplay = num("7"))),
                ),
            ),
        )

        val rows = StepSpineMapper.buildRows(listOf(twoCalc, longCalc, guards, checks, signChart, caseSplit, nested))

        assertIs<InlineStepFigure.Calculations>(rows[0].slides[0].inlineFigure)
        assertNull(rows[0].slides[0].drilldown)

        assertNull(rows[1].slides[0].inlineFigure)
        val calcTarget = assertIs<StepDrilldownTarget.CalculationsTarget>(rows[1].slides[0].drilldown)
        assertEquals(7, calcTarget.lines.size)

        assertIs<InlineStepFigure.DomainGuards>(rows[2].slides[0].inlineFigure)
        assertIs<InlineStepFigure.RootChecks>(rows[3].slides[0].inlineFigure)
        assertIs<InlineStepFigure.SignChart>(rows[4].slides[0].inlineFigure)
        assertIs<StepDrilldownTarget.CaseSplitTarget>(rows[5].slides[0].drilldown)
        val nestedTarget = assertIs<StepDrilldownTarget.NestedStepsTarget>(rows[6].slides[0].drilldown)
        assertEquals(1, nestedTarget.steps.size)
    }

    @Test
    fun initialWalkStateAutoExpandsStepOneInGuidedModeOnly() {
        val rows = sampleRows()
        val guided = SpineWalkState.initial(rows, expandAll = false)
        assertEquals(ActiveSpineTarget.Step(0), guided.target)
        assertEquals(0, guided.substep)
        assertEquals(GuideControlsMode.WALKING, guided.guideMode(rows, expandAll = false))

        val expandedAll = SpineWalkState.initial(rows, expandAll = true)
        assertEquals(ActiveSpineTarget.None, expandedAll.target)
        assertEquals(GuideControlsMode.HIDDEN, expandedAll.guideMode(rows, expandAll = true))

        val empty = SpineWalkState.initial(emptyList(), expandAll = false)
        assertEquals(ActiveSpineTarget.None, empty.target)
        assertEquals(GuideControlsMode.HIDDEN, empty.guideMode(emptyList(), expandAll = false))
    }

    @Test
    fun walkStateAdvancesAndRetreatsAcrossSubstepsStepsAndSolution() {
        val rows = sampleRows()
        var state = SpineWalkState()
        assertEquals(GuideControlsMode.INITIAL, state.guideMode(rows, expandAll = false))

        state = state.advance(rows)
        assertEquals(SpineWalkState(ActiveSpineTarget.Step(0), 0), state)
        assertTrue(state.isStepExpanded(0))
        assertTrue(state.hasSpotlight())

        state = state.advance(rows)
        assertEquals(SpineWalkState(ActiveSpineTarget.Step(0), 1), state)

        state = state.advance(rows)
        assertEquals(SpineWalkState(ActiveSpineTarget.Step(1), 0), state)

        state = state.advance(rows)
        assertEquals(SpineWalkState(ActiveSpineTarget.Solution, 0), state)
        assertTrue(state.isSolutionFocused())
        assertEquals(GuideControlsMode.AT_SOLUTION, state.guideMode(rows, expandAll = false))

        // Advancing past Solution is idempotent.
        assertEquals(state, state.advance(rows))

        state = state.retreat(rows)
        assertEquals(SpineWalkState(ActiveSpineTarget.Step(1), 0), state)

        state = state.retreat(rows)
        assertEquals(SpineWalkState(ActiveSpineTarget.Step(0), 1), state)

        state = state.retreat(rows)
        assertEquals(SpineWalkState(ActiveSpineTarget.Step(0), 0), state)

        state = state.retreat(rows)
        assertEquals(SpineWalkState(ActiveSpineTarget.None, 0), state)
        assertFalse(state.hasSpotlight())
        assertEquals(GuideControlsMode.INITIAL, state.guideMode(rows, expandAll = false))

        // Retreating from None is idempotent.
        assertEquals(state, state.retreat(rows))
    }

    @Test
    fun directNavigationClampsBoundsAndCollapseClearsSpotlight() {
        val rows = sampleRows()
        val initial = SpineWalkState.initial(rows, expandAll = false)
        assertEquals(initial, initial.openStep(99, rows))

        val clamped = initial.selectSubstep(0, 42, rows)
        assertEquals(1, clamped.substep)
        assertEquals(clamped, clamped.openStep(0, rows), "Returning from the plot keeps the active slide")
        assertEquals(SpineWalkState(ActiveSpineTarget.Step(1), 0), clamped.openStep(1, rows))
        assertEquals(1, clamped.activeSubstepFor(0, rows[0].slides.size))
        assertEquals(0, clamped.activeSubstepFor(1, rows[1].slides.size))

        val collapsed = clamped.collapse()
        assertFalse(collapsed.hasSpotlight())
        assertNotNull(rows[0].slides.firstOrNull())
    }

    private fun sampleRows(): List<VerticalStepRowModel> = StepSpineMapper.buildRows(
        listOf(
            StepCardDto(
                index = 0,
                text = "Factor",
                beforeDisplay = sym("a"),
                afterDisplay = sym("b"),
                substeps = listOf(
                    StepCardDto(index = 0, text = "Sub 1", beforeDisplay = sym("a"), afterDisplay = sym("a1")),
                    StepCardDto(index = 1, text = "Sub 2", beforeDisplay = sym("a1"), afterDisplay = sym("b")),
                ),
            ),
            StepCardDto(
                index = 1,
                text = "Solve",
                beforeDisplay = sym("b"),
                afterDisplay = sym("c"),
            ),
        ),
    )
}
