package org.rustmath.ui.screens

import org.rustmath.model.ConditionalBranchDto
import org.rustmath.model.StepCardDto
import org.rustmath.model.TextSpanDto
import kotlin.test.Test
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class ConditionalBranchTest {
    @Test
    fun onlyAVisibleMatchingConclusionReplacesTheBranchAnswer() {
        val answer = listOf(TextSpanDto.Text("a = 0"))
        val last = StepCardDto(kind = "conclusion", summarySpans = answer)
        val branch = ConditionalBranchDto(steps = listOf(last), answerSpans = answer)
        assertFalse(branch.needsAnswer())
        assertFalse(branch.copy(steps = emptyList(), answerSpans = emptyList()).needsAnswer())
        assertTrue(branch.copy(steps = emptyList()).needsAnswer())
        assertTrue(branch.copy(steps = listOf(last.copy(kind = "transform"))).needsAnswer())
        assertTrue(branch.copy(steps = listOf(last.copy(substeps = listOf(StepCardDto())))).needsAnswer())
        assertTrue(branch.copy(answerSpans = listOf(TextSpanDto.Text("a = 1"))).needsAnswer())
    }
}
