package org.rustmath.ui

import org.rustmath.model.CaseItemDto
import org.rustmath.model.ConditionalBranchDto
import org.rustmath.model.LocaleDto
import org.rustmath.model.StepCardDto
import org.rustmath.model.StepDetailDto
import org.rustmath.ui.i18n.uiStringsFor
import org.rustmath.ui.screens.ConditionalBranchesView
import org.rustmath.ui.screens.FocusModeView
import org.rustmath.ui.screens.steps.CaseSplitDrilldownContent
import org.rustmath.ui.screens.steps.StepDrilldownTarget
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class StepAccessibilityTest {
    @Test
    fun focusModeNamesThePreviousActionInEveryLocale() {
        for (locale in LocaleDto.entries) {
            val strings = uiStringsFor(locale)
            var previous = false
            UiScene(locale = locale) {
                FocusModeView(1, 3, strings, { previous = true }, {})
            }.use { ui ->
                ui.render()
                ui.button(strings.previousStep).click()
                assertTrue(previous)
            }
        }
    }

    @Test
    fun branchSlidesAndNestedProofWorkFromBothRoutes() {
        val strings = uiStringsFor(LocaleDto.EN)
        val nested = StepDetailDto.CaseSplit()
        val parent = StepCardDto(
            index = 0, text = "Parent",
            substeps = listOf(
                StepCardDto(index = 1, text = "First"),
                StepCardDto(index = 2, text = "Second", detail = nested),
            ),
        )
        val branches = listOf(ConditionalBranchDto(steps = listOf(parent)))
        val split = StepDetailDto.CaseSplit(items = listOf(CaseItemDto.ConditionalLeaf(0)))
        for (insideSplit in listOf(false, true)) {
            var opened: StepDrilldownTarget? = null
            UiScene {
                if (insideSplit) {
                    CaseSplitDrilldownContent(split, branches, null, strings, {}, { opened = it })
                } else {
                    ConditionalBranchesView(branches, strings, expandAllByDefault = true, onOpenWhy = {}, onOpenDrilldown = { opened = it })
                }
            }.use { ui ->
                ui.render()
                assertTrue(ui.nodes.any { it.hasText("First") })
                ui.button(strings.nextStepGuide).click()
                ui.render()
                assertTrue(ui.nodes.any { it.hasText("Second") })
                ui.button(strings.explainHow).click()
                assertEquals(nested, (opened as StepDrilldownTarget.CaseSplitTarget).detail)
                ui.button(strings.previousStep).click()
                ui.render()
                assertTrue(ui.nodes.any { it.hasText("First") })
                ui.button(strings.closeStepLabel).click()
                ui.render()
                assertTrue(ui.nodes.any { it.clickable && it.hasText("Parent") })
            }
        }
    }
}
