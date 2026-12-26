package org.rustmath.ui.screens

import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.padding
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Surface
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableIntStateOf
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.remember
import androidx.compose.runtime.setValue
import androidx.compose.ui.Modifier
import androidx.compose.ui.semantics.heading
import androidx.compose.ui.semantics.semantics
import androidx.compose.ui.text.font.FontWeight
import org.rustmath.model.ConditionalBranchDto
import org.rustmath.model.StepCardDto
import org.rustmath.model.TheoryCardDto
import org.rustmath.ui.components.DomainLine
import org.rustmath.ui.components.StatusBadge
import org.rustmath.ui.i18n.UiStrings
import org.rustmath.ui.math.TextSpansView
import org.rustmath.ui.screens.steps.StepDrilldownTarget
import org.rustmath.ui.screens.steps.StepSpineMapper
import org.rustmath.ui.screens.steps.VerticalStepRow
import org.rustmath.ui.theme.FluidShapes
import org.rustmath.ui.theme.FluidSpacing
import org.rustmath.ui.theme.MathTextSize

// A nested slide may replace its parent's summary, so keep a separate answer in that case.
internal fun ConditionalBranchDto.needsAnswer(): Boolean {
    val last = steps.lastOrNull()
    return answerSpans.isNotEmpty() && (last?.kind != "conclusion" ||
        last.substeps.isNotEmpty() || last.summarySpans != answerSpans)
}

@Composable
internal fun ConditionalBranchesView(
    branches: List<ConditionalBranchDto>,
    strings: UiStrings,
    expandAllByDefault: Boolean = false,
    theoryCards: Map<String, TheoryCardDto>? = null,
    onOpenWhy: (StepCardDto) -> Unit,
    onOpenDrilldown: (StepDrilldownTarget) -> Unit,
) {
    Column(verticalArrangement = Arrangement.spacedBy(FluidSpacing.Small), modifier = Modifier.fillMaxWidth()) {
        branches.forEachIndexed { index, branch ->
            BranchCard(branch, strings, theoryCards, onOpenWhy, onOpenDrilldown, index, expandAllByDefault)
        }
    }
}

/** Shared by the main solution, a conditional leaf and a self-contained case proof. */
@Composable
internal fun BranchCard(
    branch: ConditionalBranchDto,
    strings: UiStrings,
    theoryCards: Map<String, TheoryCardDto>?,
    onOpenWhy: (StepCardDto) -> Unit,
    onOpenDrilldown: (StepDrilldownTarget) -> Unit,
    index: Int? = null,
    initiallyExpanded: Boolean = true,
    suppressCondition: Boolean = false,
    proofHeading: @Composable () -> Unit = {},
) {
    val scheme = MaterialTheme.colorScheme
    Surface(
        shape = FluidShapes.CardCompact,
        color = scheme.surfaceContainerLow,
        modifier = Modifier.fillMaxWidth(),
    ) {
        Column(
            verticalArrangement = Arrangement.spacedBy(FluidSpacing.Small),
            modifier = Modifier.padding(FluidSpacing.Medium),
        ) {
            if (index != null) {
                Text("#${index + 1}", style = MaterialTheme.typography.labelMedium, color = scheme.onSurfaceVariant)
            }
            if (!suppressCondition && branch.conditionSpans.isNotEmpty()) {
                TextSpansView(
                    spans = branch.conditionSpans,
                    textStyle = MaterialTheme.typography.titleSmall,
                    mathFontSize = MathTextSize.Inline,
                    textColor = scheme.onSurface,
                    modifier = Modifier.semantics { heading() },
                )
            }
            proofHeading()
            CaseStepsColumn(branch.steps, theoryCards, strings, initiallyExpanded, onOpenWhy, onOpenDrilldown)
            if (branch.needsAnswer()) {
                TextSpansView(
                    spans = branch.answerSpans,
                    textStyle = MaterialTheme.typography.titleMedium,
                    mathFontSize = MathTextSize.Explanation,
                    textColor = scheme.onSurface,
                    mathFontWeight = FontWeight.Bold,
                )
            }
            DomainLine(branch.domain, branch.domainSpans, strings)
            if (branch.confidence == "numeric") {
                StatusBadge(branch.confidenceLabel.ifBlank { strings.verifiedNumeric })
            }
        }
    }
}

@Composable
internal fun CaseStepsColumn(
    steps: List<StepCardDto>,
    theoryCards: Map<String, TheoryCardDto>?,
    strings: UiStrings,
    initiallyExpanded: Boolean,
    onOpenWhy: (StepCardDto) -> Unit,
    onOpenDrilldown: (StepDrilldownTarget) -> Unit,
) {
    val rows = remember(steps, theoryCards) { StepSpineMapper.buildRows(steps, theoryCards) }
    rows.forEach { row ->
        var expanded by remember(row, initiallyExpanded) { mutableStateOf(initiallyExpanded) }
        var slide by remember(row) { mutableIntStateOf(0) }
        VerticalStepRow(
            row = row,
            isExpanded = expanded,
            isDimmed = false,
            activeSlideIndex = slide,
            hasNextMainStep = false,
            showCloseButton = true,
            strings = strings,
            onExpand = { expanded = true },
            onCollapse = { expanded = false },
            onSelectSlide = { slide = it },
            onAdvancePastLastSlide = {},
            onOpenWhy = onOpenWhy,
            onOpenDrilldown = onOpenDrilldown,
        )
    }
}
