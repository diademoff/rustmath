package org.rustmath.ui.screens

import androidx.compose.foundation.background
import androidx.compose.foundation.horizontalScroll
import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.PaddingValues
import androidx.compose.foundation.layout.Row
import androidx.compose.foundation.layout.Spacer
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.size
import androidx.compose.foundation.layout.width
import androidx.compose.foundation.rememberScrollState
import androidx.compose.foundation.shape.RoundedCornerShape
import androidx.compose.material3.CardDefaults
import androidx.compose.material3.ElevatedCard
import androidx.compose.material3.Icon
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.OutlinedButton
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.runtime.CompositionLocalProvider
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.remember
import androidx.compose.runtime.setValue
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.draw.clip
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.text.font.FontWeight
import androidx.compose.ui.unit.TextUnit
import androidx.compose.ui.unit.dp
import androidx.compose.ui.unit.sp
import org.rustmath.model.BranchConnectorDto
import org.rustmath.model.CalcLineDto
import org.rustmath.model.CaseItemDto
import org.rustmath.model.DomainGuardItemDto
import org.rustmath.model.StepCardDto
import org.rustmath.model.StepDetailDto
import org.rustmath.model.SubProofDto
import org.rustmath.model.TextSpanDto
import org.rustmath.model.TheoryCardDto
import org.rustmath.ui.i18n.UiStrings
import org.rustmath.ui.icons.RustMathIcons
import org.rustmath.ui.math.DisplayFormulaView
import org.rustmath.ui.math.DisplayText
import org.rustmath.ui.math.LocalMathFonts
import org.rustmath.ui.math.TextSpansView
import org.rustmath.ui.math.rememberMathFontSet

/** Guards nested sub-proof rendering so malformed data cannot recurse without bound. */
private const val MAX_DETAIL_DEPTH = 4

// One step of the solution spine: verified summary, resulting formula, disclosure toggle.
@Composable
internal fun StepCardView(
    step: StepCardDto,
    strings: UiStrings,
    expandAllByDefault: Boolean = false,
    showDetails: Boolean = true,
    depth: Int = 0,
    showBefore: Boolean = false,
    theoryCards: Map<String, TheoryCardDto>? = null,
    onOpenWhy: (StepCardDto) -> Unit,
) {
    ElevatedCard(
        shape = RoundedCornerShape(18.dp),
        colors = CardDefaults.elevatedCardColors(
            containerColor = MaterialTheme.colorScheme.surfaceContainerLowest,
        ),
        elevation = CardDefaults.elevatedCardElevation(defaultElevation = 2.dp),
        modifier = Modifier.fillMaxWidth(),
    ) {
        Column(
            verticalArrangement = Arrangement.spacedBy(10.dp),
            modifier = Modifier.padding(16.dp),
        ) {
            StepHeader(step, strings, theoryCards, onOpenWhy)
            StepBody(step, strings, showBefore)
            if (showDetails && (step.detail != null || step.substeps.isNotEmpty())) {
                CalculationAccordion(step, strings, expandAllByDefault, depth, theoryCards, onOpenWhy)
            }
        }
    }
}
@Composable
private fun StepHeader(
    step: StepCardDto,
    strings: UiStrings,
    theoryCards: Map<String, TheoryCardDto>?,
    onOpenWhy: (StepCardDto) -> Unit,
) {
    Row(
        verticalAlignment = Alignment.CenterVertically,
        horizontalArrangement = Arrangement.spacedBy(8.dp),
        modifier = Modifier.fillMaxWidth(),
    ) {
        Text("${step.index + 1}", style = MaterialTheme.typography.titleMedium, color = MaterialTheme.colorScheme.primary)
        Box(modifier = Modifier.weight(1f)) {
            if (step.titleSpans.isNotEmpty()) {
                TextSpansView(step.titleSpans, MaterialTheme.typography.titleMedium, 16.sp, MaterialTheme.colorScheme.primary)
            } else {
                Text(step.text, style = MaterialTheme.typography.titleMedium, color = MaterialTheme.colorScheme.primary)
            }
        }
        if (step.confidence == "numeric") {
            Text(
                step.confidenceLabel.ifBlank { strings.verifiedNumeric },
                style = MaterialTheme.typography.labelMedium,
                color = MaterialTheme.colorScheme.onSecondaryContainer,
                modifier = Modifier
                    .clip(RoundedCornerShape(999.dp))
                    .background(MaterialTheme.colorScheme.secondaryContainer)
                    .padding(horizontal = 8.dp, vertical = 3.dp),
            )
        }
        val showWhy = if (theoryCards != null) hasSubstantiveWhy(step, theoryCards) else (step.whyId != null || step.why != null)
        if (showWhy) {
            OutlinedButton(
                onClick = { onOpenWhy(step) },
                shape = RoundedCornerShape(20.dp),
                contentPadding = PaddingValues(horizontal = 12.dp, vertical = 4.dp),
            ) {
                Icon(RustMathIcons.Lightbulb, null, tint = MaterialTheme.colorScheme.primary, modifier = Modifier.size(16.dp))
                Spacer(Modifier.width(4.dp))
                Text(strings.whyButton, style = MaterialTheme.typography.labelLarge)
            }
        }
    }
}
@Composable
private fun StepBody(step: StepCardDto, strings: UiStrings, showBefore: Boolean) {
    if (step.kind == "conclusion") {
        if (step.summarySpans.isNotEmpty()) {
            TextSpansView(step.summarySpans, MaterialTheme.typography.bodyLarge, 18.sp, MaterialTheme.colorScheme.onSurface)
        } else {
            Text(step.text, style = MaterialTheme.typography.bodyLarge, color = MaterialTheme.colorScheme.onSurface)
        }
        return
    }
    val after = step.afterDisplay
    if (after == null) {
        if (showBefore && step.before != step.after) {
            RewriteTransition(step.before, step.after, 18.sp, 20.sp, MaterialTheme.colorScheme.onSurface)
        } else {
            Text(step.after, fontSize = 20.sp, color = MaterialTheme.colorScheme.onSurface)
        }
        return
    }
    val before = step.beforeDisplay
    if (showBefore && before != null && before != after) {
        Text(
            text = strings.fromExpressionLabel,
            style = MaterialTheme.typography.labelMedium,
            color = MaterialTheme.colorScheme.onSurfaceVariant,
        )
        Box(Modifier.horizontalScroll(rememberScrollState())) {
            DisplayFormulaView(before, 18.sp, MaterialTheme.colorScheme.onSurfaceVariant)
        }
        Text("↓", fontSize = 18.sp, color = MaterialTheme.colorScheme.primary, fontWeight = FontWeight.Bold)
    }
    Box(Modifier.horizontalScroll(rememberScrollState())) {
        DisplayFormulaView(after, 22.sp, MaterialTheme.colorScheme.onSurface)
    }
}
@Composable
private fun CalculationAccordion(
    step: StepCardDto,
    strings: UiStrings,
    expandAllByDefault: Boolean,
    depth: Int,
    theoryCards: Map<String, TheoryCardDto>?,
    onOpenWhy: (StepCardDto) -> Unit,
) {
    var expanded by remember(step, depth, expandAllByDefault) { mutableStateOf(expandAllByDefault) }
    OutlinedButton(
        onClick = { expanded = !expanded },
        shape = RoundedCornerShape(20.dp),
        modifier = Modifier.horizontalScroll(rememberScrollState()),
    ) {
        Text(
            text = if (expanded) "${strings.hideCalculations} ▴" else "${strings.showCalculations} ▾",
            style = MaterialTheme.typography.labelLarge,
        )
    }
    if (!expanded) return
    step.detail?.let { StepDetailView(it, strings, expandAllByDefault, depth, theoryCards, onOpenWhy) }
    if (depth < MAX_DETAIL_DEPTH) {
        step.substeps.forEach {
            StepCardView(it, strings, expandAllByDefault, depth = depth + 1, theoryCards = theoryCards, onOpenWhy = onOpenWhy)
        }
    }
}
@Composable
private fun StepDetailView(
    detail: StepDetailDto,
    strings: UiStrings,
    expandAllByDefault: Boolean,
    depth: Int,
    theoryCards: Map<String, TheoryCardDto>?,
    onOpenWhy: (StepCardDto) -> Unit,
) {
    when (detail) {
        is StepDetailDto.Calculations -> CalculationLines(detail.lines)
        is StepDetailDto.DomainGuards -> DomainGuardLines(detail.items, strings)
        is StepDetailDto.SubProof -> SubProofBody(detail.proof, strings, expandAllByDefault, depth, theoryCards, onOpenWhy)
        is StepDetailDto.CaseSplit -> CaseSplitBody(detail, strings, expandAllByDefault, depth, theoryCards, onOpenWhy)
        is StepDetailDto.RootChecks -> RootCheckView(detail.checks, strings)
        is StepDetailDto.SignChart -> NumberLineSignChartView(detail.chart, strings)
    }
}
@Composable
private fun CalculationLines(lines: List<CalcLineDto>) {
    val scheme = MaterialTheme.colorScheme
    val mathFonts = rememberMathFontSet()
    CompositionLocalProvider(LocalMathFonts provides mathFonts) {
        lines.forEach { line ->
            Row(
                verticalAlignment = Alignment.CenterVertically,
                horizontalArrangement = Arrangement.spacedBy(6.dp),
                modifier = Modifier.horizontalScroll(rememberScrollState()),
            ) {
                line.lhs?.let {
                    DisplayFormulaView(it, 16.sp, scheme.onSurfaceVariant)
                    if (line.formula != null || line.chain.isNotEmpty()) {
                        DisplayText("=", 16.sp, scheme.onSurfaceVariant)
                    }
                }
                line.formula?.let { DisplayFormulaView(it, 18.sp, scheme.onSurface) }
                line.chain.forEachIndexed { index, node ->
                    if (index > 0 || line.formula != null) DisplayText("=", 16.sp, scheme.onSurfaceVariant)
                    DisplayFormulaView(node, 16.sp, scheme.onSurface)
                }
                val indetDisplay = line.indeterminateDisplay
                if (indetDisplay != null) {
                    Row(
                        verticalAlignment = Alignment.CenterVertically,
                        horizontalArrangement = Arrangement.spacedBy(2.dp),
                        modifier = Modifier.padding(start = 6.dp),
                    ) {
                        DisplayText("[", 16.sp, scheme.onSurfaceVariant)
                        DisplayFormulaView(indetDisplay, 15.sp, scheme.onSurfaceVariant, showDiffHighlights = false)
                        DisplayText("]", 16.sp, scheme.onSurfaceVariant)
                    }
                } else {
                    line.indeterminate?.let { Text(it, style = MaterialTheme.typography.bodyMedium) }
                }
                if (line.confidenceLabel.isNotBlank()) {
                    Text(line.confidenceLabel, style = MaterialTheme.typography.labelSmall)
                }
            }
        }
    }
}
@Composable
private fun DomainGuardLines(items: List<DomainGuardItemDto>, strings: UiStrings) {
    Text(strings.domainRestrictionsLabel, style = MaterialTheme.typography.labelLarge, color = MaterialTheme.colorScheme.primary)
    items.forEach { item ->
        Box(Modifier.horizontalScroll(rememberScrollState())) {
            DisplayFormulaView(item.constraint, 18.sp, MaterialTheme.colorScheme.onSurface)
        }
        item.simplified.forEach { node ->
            Box(Modifier.horizontalScroll(rememberScrollState())) {
                DisplayFormulaView(node, 15.sp, MaterialTheme.colorScheme.onSurfaceVariant)
            }
        }
    }
}

@Composable
private fun SubProofBody(
    proof: SubProofDto,
    strings: UiStrings,
    expandAllByDefault: Boolean,
    depth: Int,
    theoryCards: Map<String, TheoryCardDto>?,
    onOpenWhy: (StepCardDto) -> Unit,
) {
    Box(Modifier.horizontalScroll(rememberScrollState())) {
        DisplayFormulaView(proof.problemDisplay, 16.sp, MaterialTheme.colorScheme.onSurfaceVariant)
    }
    if (proof.methodLabel.isNotBlank()) {
        Text(proof.methodLabel, style = MaterialTheme.typography.labelMedium)
    }
    if (depth < MAX_DETAIL_DEPTH) {
        proof.steps.forEach {
            StepCardView(it, strings, expandAllByDefault, depth = depth + 1, theoryCards = theoryCards, onOpenWhy = onOpenWhy)
        }
    }
    if (proof.answerSpans.isNotEmpty()) {
        TextSpansView(proof.answerSpans, MaterialTheme.typography.bodyLarge, 18.sp, MaterialTheme.colorScheme.primary)
    }
    if (proof.domainSpans.isNotEmpty()) {
        TextSpansView(
            spans = listOf(TextSpanDto.Text("${strings.domainLabel}: ")) + proof.domainSpans,
            textStyle = MaterialTheme.typography.bodySmall,
            mathFontSize = 14.sp,
            textColor = MaterialTheme.colorScheme.onSurfaceVariant,
            showDiffHighlights = false,
        )
    } else if (proof.domain.isNotBlank()) {
        Text("${strings.domainLabel}: ${proof.domain}", style = MaterialTheme.typography.bodySmall)
    }
    if (proof.confidenceLabel.isNotBlank()) {
        Text(proof.confidenceLabel, style = MaterialTheme.typography.labelSmall, color = MaterialTheme.colorScheme.primary)
    }
}

@Composable
private fun CaseSplitBody(
    detail: StepDetailDto.CaseSplit,
    strings: UiStrings,
    expandAllByDefault: Boolean,
    depth: Int,
    theoryCards: Map<String, TheoryCardDto>?,
    onOpenWhy: (StepCardDto) -> Unit,
) {
    val connector = if (detail.connector == BranchConnectorDto.OR) "∨" else "∧"
    detail.items.forEachIndexed { index, item ->
        if (index > 0) Text(connector, style = MaterialTheme.typography.bodyMedium)
        CaseItemView(item, strings, expandAllByDefault, depth, theoryCards, onOpenWhy)
    }
}

@Composable
private fun CaseItemView(
    item: CaseItemDto,
    strings: UiStrings,
    expandAllByDefault: Boolean,
    depth: Int,
    theoryCards: Map<String, TheoryCardDto>?,
    onOpenWhy: (StepCardDto) -> Unit,
) {
    when (item) {
        is CaseItemDto.Branch -> {
            item.guard?.let { Box(Modifier.horizontalScroll(rememberScrollState())) { DisplayFormulaView(it, 15.sp, MaterialTheme.colorScheme.onSurfaceVariant) } }
            SubProofBody(item.subproof, strings, expandAllByDefault, depth + 1, theoryCards, onOpenWhy)
        }
        is CaseItemDto.Group -> {
            if (item.guard.isNotEmpty()) {
                TextSpansView(item.guard, MaterialTheme.typography.bodyMedium, 15.sp, MaterialTheme.colorScheme.onSurfaceVariant)
            }
            if (depth < MAX_DETAIL_DEPTH) {
                item.children.forEach { CaseItemView(it, strings, expandAllByDefault, depth + 1, theoryCards, onOpenWhy) }
            }
        }
        is CaseItemDto.ConditionalLeaf -> Text("#${item.branchIndex + 1}", style = MaterialTheme.typography.labelSmall, color = MaterialTheme.colorScheme.onSurfaceVariant)
    }
}

/** Legacy textual transition used when a step has no structured display tree. */
@Composable
internal fun RewriteTransition(
    before: String,
    after: String,
    beforeFontSize: TextUnit,
    afterFontSize: TextUnit,
    afterColor: Color,
) {
    Text(before, fontSize = beforeFontSize, color = MaterialTheme.colorScheme.onSurfaceVariant)
    Row(
        verticalAlignment = Alignment.CenterVertically,
        horizontalArrangement = Arrangement.spacedBy(10.dp),
        modifier = Modifier.fillMaxWidth(),
    ) {
        Text("↓", fontSize = beforeFontSize, color = MaterialTheme.colorScheme.primary, fontWeight = FontWeight.Bold)
        Text(after, fontSize = afterFontSize, color = afterColor)
    }
}
