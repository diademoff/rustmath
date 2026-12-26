package org.rustmath.ui

import androidx.compose.ui.semantics.Role
import androidx.compose.ui.semantics.SemanticsProperties
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue
import org.rustmath.model.CaseItemDto
import org.rustmath.model.ConditionalBranchDto
import org.rustmath.model.LocaleDto
import org.rustmath.model.PropertyRowDto
import org.rustmath.model.PropertySectionDto
import org.rustmath.model.StepCardDto
import org.rustmath.model.StepDetailDto
import org.rustmath.model.TextSpanDto
import org.rustmath.ui.i18n.uiStringsFor
import org.rustmath.ui.screens.ConditionalBranchesView
import org.rustmath.ui.screens.FocusModeView
import org.rustmath.ui.screens.StructuredSectionsView
import org.rustmath.ui.screens.steps.CaseSplitDrilldownContent
import org.rustmath.ui.screens.steps.StepDrilldownTarget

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
    fun sectionHeadingsExposeTheirActualStateAtLargeFontSizes() {
        val sections = listOf(
            PropertySectionDto("one", "Status", listOf(PropertyRowDto("Label", listOf(TextSpanDto.Text("Value"))))),
        )
        for (locale in listOf(LocaleDto.RU, LocaleDto.AR)) {
            val strings = uiStringsFor(locale)
            UiScene(locale = locale, width = 320, fontScale = 1.5f) {
                StructuredSectionsView(sections, strings = strings)
            }.use { ui ->
                ui.render()
                val header = ui.button("Status")
                assertTrue(SemanticsProperties.Heading in header.config)
                assertEquals(Role.Button, header.config[SemanticsProperties.Role])
                assertTrue(header.boundsInRoot.height >= 48f)
                assertEquals(strings.expanded, header.config[SemanticsProperties.StateDescription])
                assertTrue(ui.nodes.any { it.hasText("Value") })
                header.click()
                ui.render()
                assertEquals(strings.collapsed, ui.button("Status").config[SemanticsProperties.StateDescription])
                assertTrue(ui.nodes.none { it.hasText("Value") })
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
                val close = ui.button(strings.closeStepLabel)
                assertTrue(close.boundsInRoot.width >= 48f && close.boundsInRoot.height >= 48f)
                close.click()
                ui.render()
                val parentButton = ui.button("Parent")
                assertEquals(strings.collapsed, parentButton.config[SemanticsProperties.StateDescription])
            }
        }
    }
}
