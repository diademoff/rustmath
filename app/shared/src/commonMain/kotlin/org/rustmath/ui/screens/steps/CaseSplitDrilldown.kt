package org.rustmath.ui.screens.steps

import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.PaddingValues
import androidx.compose.foundation.layout.Spacer
import androidx.compose.foundation.layout.fillMaxSize
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.height
import androidx.compose.foundation.lazy.LazyColumn
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.runtime.remember
import androidx.compose.ui.Modifier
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
import org.rustmath.ui.screens.BranchCard
import org.rustmath.ui.theme.FluidSpacing
import org.rustmath.ui.theme.MathTextSize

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
        contentPadding = PaddingValues(horizontal = FluidSpacing.Screen, vertical = FluidSpacing.Standard),
        verticalArrangement = Arrangement.spacedBy(FluidSpacing.Medium),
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
        item(key = "case_tail_spacer", contentType = "spacer") { Spacer(Modifier.height(FluidSpacing.Section)) }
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
        is CaseItemDto.Branch -> {
            val proof = item.subproof
            val branch = remember(item) {
                ConditionalBranchDto(
                    conditionSpans = item.guard?.let { listOf(TextSpanDto.Math(it)) }.orEmpty(),
                    steps = proof.steps,
                    answerSpans = proof.answerSpans,
                    domain = proof.domain,
                    domainSpans = proof.domainSpans,
                    confidence = proof.confidence,
                    confidenceLabel = proof.confidenceLabel,
                )
            }
            BranchCard(branch, strings, theoryCards, onOpenWhy, onPushDrilldown) {
                if (proof.problemDisplay != item.guard && proof.problemDisplay != proof.steps.firstOrNull()?.beforeDisplay) {
                    MathScroll { DisplayFormulaView(proof.problemDisplay, MathTextSize.Inline, scheme.onSurface) }
                }
                if (proof.methodLabel.isNotBlank()) {
                    Text(proof.methodLabel, style = MaterialTheme.typography.labelMedium, color = scheme.onSurfaceVariant)
                }
            }
        }

        is CaseItemDto.Group -> Column(verticalArrangement = Arrangement.spacedBy(FluidSpacing.Small), modifier = Modifier.fillMaxWidth()) {
            val hasGuard = item.guard.isNotEmpty()
            if (hasGuard) {
                TextSpansView(item.guard, MaterialTheme.typography.labelLarge, MathTextSize.Inline, scheme.onSurface)
            }
            if (depth < MAX_DRILLDOWN_DEPTH) {
                item.children.forEach { CaseItemBlock(it, branches, theoryCards, depth + 1, hasGuard, strings, onOpenWhy, onPushDrilldown) }
            }
        }

        is CaseItemDto.ConditionalLeaf -> {
            val branch = branches.getOrNull(item.branchIndex)
            if (branch != null) {
                BranchCard(branch, strings, theoryCards, onOpenWhy, onPushDrilldown, suppressCondition = suppressLeafCondition)
            } else {
                Text("#${item.branchIndex + 1}", style = MaterialTheme.typography.labelMedium, color = scheme.onSurfaceVariant)
            }
        }
    }
}
