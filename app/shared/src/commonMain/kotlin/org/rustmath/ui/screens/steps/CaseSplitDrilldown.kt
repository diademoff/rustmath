package org.rustmath.ui.screens.steps

import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.PaddingValues
import androidx.compose.foundation.layout.Spacer
import androidx.compose.foundation.layout.fillMaxSize
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.height
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.lazy.LazyColumn
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Surface
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.runtime.remember
import androidx.compose.ui.Modifier
import androidx.compose.ui.text.font.FontWeight
import androidx.compose.ui.unit.dp
import androidx.compose.ui.unit.sp
import org.rustmath.model.BranchConnectorDto
import org.rustmath.model.CaseItemDto
import org.rustmath.model.ConditionalBranchDto
import org.rustmath.model.StepCardDto
import org.rustmath.model.StepDetailDto
import org.rustmath.model.TextSpanDto
import org.rustmath.model.TheoryCardDto
import org.rustmath.ui.MathScroll
import org.rustmath.ui.i18n.UiStrings
import org.rustmath.ui.math.DisplayFormulaView
import org.rustmath.ui.math.TextSpansView
import org.rustmath.ui.screens.needsAnswer
import org.rustmath.ui.theme.FluidShapes

@Composable
internal fun CaseSplitDrilldownContent(
    detail: StepDetailDto.CaseSplit,
    branches: List<ConditionalBranchDto>,
    theoryCards: Map<String, TheoryCardDto>?,
    strings: UiStrings,
    onOpenWhy: (StepCardDto) -> Unit,
    onPushDrilldown: (StepDrilldownTarget) -> Unit,
) {
    val connector = if (detail.connector == BranchConnectorDto.OR) "∨" else "∧"
    LazyColumn(
        contentPadding = PaddingValues(horizontal = 16.dp, vertical = 14.dp),
        verticalArrangement = Arrangement.spacedBy(12.dp),
        modifier = Modifier.fillMaxSize(),
    ) {
        detail.items.forEachIndexed { idx, item ->
            if (idx > 0) {
                item(key = "conn_$idx", contentType = "connector") {
                    Text(connector, style = MaterialTheme.typography.titleMedium, color = MaterialTheme.colorScheme.primary)
                }
            }
            item(key = "case_$idx", contentType = "case_item") {
                CaseItemBlock(item, branches, theoryCards, 0, false, strings, onOpenWhy, onPushDrilldown)
            }
        }
        item(key = "case_tail_spacer", contentType = "spacer") { Spacer(Modifier.height(24.dp)) }
    }
}

@Composable
private fun CaseItemBlock(
    item: CaseItemDto,
    branches: List<ConditionalBranchDto>,
    theoryCards: Map<String, TheoryCardDto>?,
    depth: Int,
    suppressLeafCondition: Boolean,
    strings: UiStrings,
    onOpenWhy: (StepCardDto) -> Unit,
    onPushDrilldown: (StepDrilldownTarget) -> Unit,
) {
    val scheme = MaterialTheme.colorScheme
    when (item) {
        is CaseItemDto.Branch -> Surface(
            shape = FluidShapes.CardCompact,
            color = scheme.surfaceContainerLow,
            modifier = Modifier.fillMaxWidth(),
        ) {
            Column(verticalArrangement = Arrangement.spacedBy(8.dp), modifier = Modifier.padding(14.dp)) {
                item.guard?.let { guard ->
                    MathScroll {
                        DisplayFormulaView(guard, 16.sp, scheme.primary)
                    }
                }
                CaseStepsColumn(item.subproof.steps, theoryCards, strings, onOpenWhy, onPushDrilldown)
                if (item.subproof.answerSpans.isNotEmpty()) {
                    TextSpansView(
                        spans = item.subproof.answerSpans,
                        textStyle = MaterialTheme.typography.titleMedium,
                        mathFontSize = 18.sp,
                        textColor = scheme.primary,
                        mathFontWeight = FontWeight.Bold,
                    )
                }
            }
        }

        is CaseItemDto.Group -> Column(verticalArrangement = Arrangement.spacedBy(8.dp), modifier = Modifier.fillMaxWidth()) {
            val hasGuard = item.guard.isNotEmpty()
            if (hasGuard) {
                TextSpansView(item.guard, MaterialTheme.typography.labelLarge, 16.sp, scheme.primary)
            }
            if (depth < MAX_DRILLDOWN_DEPTH) {
                item.children.forEach { CaseItemBlock(it, branches, theoryCards, depth + 1, hasGuard, strings, onOpenWhy, onPushDrilldown) }
            }
        }

        is CaseItemDto.ConditionalLeaf -> {
            val branch = branches.getOrNull(item.branchIndex)
            if (branch != null) {
                ConditionalLeafCard(branch, theoryCards, suppressLeafCondition, strings, onOpenWhy, onPushDrilldown)
            } else {
                Text("#${item.branchIndex + 1}", style = MaterialTheme.typography.labelMedium, color = scheme.onSurfaceVariant)
            }
        }
    }
}

@Composable
private fun ConditionalLeafCard(
    branch: ConditionalBranchDto,
    theoryCards: Map<String, TheoryCardDto>?,
    suppressCondition: Boolean,
    strings: UiStrings,
    onOpenWhy: (StepCardDto) -> Unit,
    onPushDrilldown: (StepDrilldownTarget) -> Unit,
) {
    val scheme = MaterialTheme.colorScheme
    Surface(
        shape = FluidShapes.CardCompact,
        color = scheme.surfaceContainerLow,
        modifier = Modifier.fillMaxWidth(),
    ) {
        Column(verticalArrangement = Arrangement.spacedBy(8.dp), modifier = Modifier.padding(14.dp)) {
            if (!suppressCondition && branch.conditionSpans.isNotEmpty()) {
                TextSpansView(branch.conditionSpans, MaterialTheme.typography.labelLarge, 16.sp, scheme.primary)
            }
            CaseStepsColumn(branch.steps, theoryCards, strings, onOpenWhy, onPushDrilldown)
            if (branch.needsAnswer()) {
                TextSpansView(
                    spans = branch.answerSpans,
                    textStyle = MaterialTheme.typography.titleMedium,
                    mathFontSize = 18.sp,
                    textColor = scheme.primary,
                    mathFontWeight = FontWeight.Bold,
                )
            }
            if (branch.domainSpans.isNotEmpty()) {
                TextSpansView(
                    spans = listOf(TextSpanDto.Text("${strings.domainLabel}: ")) + branch.domainSpans,
                    textStyle = MaterialTheme.typography.bodySmall,
                    mathFontSize = 14.sp,
                    textColor = scheme.onSurfaceVariant,
                    showDiffHighlights = false,
                )
            } else if (branch.domain.isNotBlank()) {
                Text("${strings.domainLabel}: ${branch.domain}", style = MaterialTheme.typography.bodySmall, color = scheme.onSurfaceVariant)
            }
        }
    }
}

@Composable
private fun CaseStepsColumn(
    steps: List<StepCardDto>,
    theoryCards: Map<String, TheoryCardDto>?,
    strings: UiStrings,
    onOpenWhy: (StepCardDto) -> Unit,
    onPushDrilldown: (StepDrilldownTarget) -> Unit,
) {
    val subRows = remember(steps, theoryCards) { StepSpineMapper.buildRows(steps, theoryCards) }
    subRows.forEach { row ->
        VerticalStepRow(
            row = row,
            isExpanded = true,
            isDimmed = false,
            activeSlideIndex = 0,
            hasNextMainStep = false,
            showCloseButton = false,
            strings = strings,
            onExpand = {},
            onCollapse = {},
            onSelectSlide = {},
            onAdvancePastLastSlide = {},
            onOpenWhy = onOpenWhy,
            onOpenDrilldown = onPushDrilldown,
        )
    }
}
