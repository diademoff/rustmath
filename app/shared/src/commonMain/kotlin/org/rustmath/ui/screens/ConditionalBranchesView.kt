package org.rustmath.ui.screens

import androidx.compose.foundation.background
import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.shape.RoundedCornerShape
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Surface
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.ui.Modifier
import androidx.compose.ui.draw.clip
import androidx.compose.ui.unit.dp
import androidx.compose.ui.unit.sp
import org.rustmath.model.ConditionalBranchDto
import org.rustmath.model.StepCardDto
import org.rustmath.model.TextSpanDto
import org.rustmath.model.TheoryCardDto
import org.rustmath.ui.i18n.UiStrings
import org.rustmath.ui.math.TextSpansView

/** Conditional solution branches with their verified steps, answer, domain, and confidence. */
@Composable
internal fun ConditionalBranchesView(
    branches: List<ConditionalBranchDto>,
    strings: UiStrings,
    expandAllByDefault: Boolean = false,
    theoryCards: Map<String, TheoryCardDto>? = null,
    onOpenWhy: (StepCardDto) -> Unit,
) {
    Column(verticalArrangement = Arrangement.spacedBy(8.dp), modifier = Modifier.fillMaxWidth()) {
        branches.forEachIndexed { index, branch ->
            BranchCard(index, branch, strings, expandAllByDefault, theoryCards, onOpenWhy)
        }
    }
}

@Composable
private fun BranchCard(
    index: Int,
    branch: ConditionalBranchDto,
    strings: UiStrings,
    expandAllByDefault: Boolean,
    theoryCards: Map<String, TheoryCardDto>?,
    onOpenWhy: (StepCardDto) -> Unit,
) {
    Surface(
        shape = RoundedCornerShape(14.dp),
        color = MaterialTheme.colorScheme.surfaceContainerLow,
        modifier = Modifier.fillMaxWidth(),
    ) {
        Column(verticalArrangement = Arrangement.spacedBy(8.dp), modifier = Modifier.padding(14.dp)) {
            Text(
                text = "#${index + 1}",
                style = MaterialTheme.typography.labelSmall,
                color = MaterialTheme.colorScheme.onSurfaceVariant,
            )
            if (branch.conditionSpans.isNotEmpty()) {
                TextSpansView(branch.conditionSpans, MaterialTheme.typography.labelLarge, 16.sp, MaterialTheme.colorScheme.primary)
            }
            branch.steps.forEach { step ->
                StepCardView(step, strings, expandAllByDefault, depth = 1, theoryCards = theoryCards, onOpenWhy = onOpenWhy)
            }
            if (branch.answerSpans.isNotEmpty()) {
                TextSpansView(branch.answerSpans, MaterialTheme.typography.bodyLarge, 18.sp, MaterialTheme.colorScheme.onSurface)
            }
            if (branch.domainSpans.isNotEmpty()) {
                TextSpansView(
                    spans = listOf(TextSpanDto.Text("${strings.domainLabel}: ")) + branch.domainSpans,
                    textStyle = MaterialTheme.typography.bodySmall,
                    mathFontSize = 14.sp,
                    textColor = MaterialTheme.colorScheme.onSurfaceVariant,
                    showDiffHighlights = false,
                )
            } else if (branch.domain.isNotBlank()) {
                Text(
                    text = "${strings.domainLabel}: ${branch.domain}",
                    style = MaterialTheme.typography.bodySmall,
                    color = MaterialTheme.colorScheme.onSurfaceVariant,
                )
            }
            if (branch.confidenceLabel.isNotBlank()) {
                Text(
                    text = branch.confidenceLabel,
                    style = MaterialTheme.typography.labelMedium,
                    color = MaterialTheme.colorScheme.onSecondaryContainer,
                    modifier = Modifier
                        .clip(RoundedCornerShape(999.dp))
                        .background(MaterialTheme.colorScheme.secondaryContainer)
                        .padding(horizontal = 8.dp, vertical = 3.dp),
                )
            }
        }
    }
}
