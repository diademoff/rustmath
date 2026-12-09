package org.rustmath.ui.screens

import androidx.compose.foundation.background
import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.ExperimentalLayoutApi
import androidx.compose.foundation.layout.FlowRow
import androidx.compose.foundation.layout.IntrinsicSize
import androidx.compose.foundation.layout.Row
import androidx.compose.foundation.layout.fillMaxHeight
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.height
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.size
import androidx.compose.foundation.layout.width
import androidx.compose.foundation.shape.RoundedCornerShape
import androidx.compose.material3.FilterChip
import androidx.compose.material3.Icon
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Surface
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.runtime.remember
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.draw.clip
import androidx.compose.ui.text.font.FontWeight
import androidx.compose.ui.unit.dp
import androidx.compose.ui.unit.sp
import org.rustmath.model.ActionHintDto
import org.rustmath.model.ErrorCodeDto
import org.rustmath.model.SolveResponse
import org.rustmath.model.TextSpanDto
import org.rustmath.model.extractCandidateVariables
import org.rustmath.ui.i18n.UiStrings
import org.rustmath.ui.icons.RustMathIcons
import org.rustmath.ui.math.TextSpansView

@Composable
internal fun LiveResultCard(
    response: SolveResponse,
    selectedTargetVar: String?,
    isStale: Boolean,
    strings: UiStrings,
    onSelectTargetVar: (String) -> Unit,
    onApplyActionHint: ((ActionHintDto) -> Unit)? = null,
    modifier: Modifier = Modifier,
) {
    val isOk = response.ok
    val accentColor = when {
        isOk -> MaterialTheme.colorScheme.primary
        response.error?.code == ErrorCodeDto.NEEDS_ASSUMPTION -> MaterialTheme.colorScheme.tertiary
        else -> MaterialTheme.colorScheme.error
    }

    Surface(
        shape = RoundedCornerShape(14.dp),
        color = MaterialTheme.colorScheme.surfaceContainerLow,
        modifier = modifier.fillMaxWidth(),
    ) {
        Row(modifier = Modifier.height(IntrinsicSize.Min)) {
            Box(
                modifier = Modifier
                    .width(4.dp)
                    .fillMaxHeight()
                    .background(accentColor),
            )
            Column(
                modifier = Modifier
                    .fillMaxWidth()
                    .padding(horizontal = 16.dp, vertical = 14.dp),
                verticalArrangement = Arrangement.spacedBy(8.dp),
            ) {
                if (isOk) {
                    LiveAnswerBody(
                        response = response,
                        isStale = isStale,
                        strings = strings,
                        onApplyActionHint = onApplyActionHint,
                    )
                } else {
                    LiveErrorBody(
                        response = response,
                        selectedTargetVar = selectedTargetVar,
                        isStale = isStale,
                        strings = strings,
                        onSelectTargetVar = onSelectTargetVar,
                        onApplyActionHint = onApplyActionHint,
                    )
                }
            }
        }
    }
}

@Composable
private fun LiveAnswerBody(
    response: SolveResponse,
    isStale: Boolean,
    strings: UiStrings,
    onApplyActionHint: ((ActionHintDto) -> Unit)?,
) {
    Row(
        verticalAlignment = Alignment.CenterVertically,
        horizontalArrangement = Arrangement.SpaceBetween,
        modifier = Modifier.fillMaxWidth(),
    ) {
        Text(
            text = strings.answerLabel,
            style = MaterialTheme.typography.labelLarge,
            color = MaterialTheme.colorScheme.onSurfaceVariant,
        )
        if (response.verify.passed) {
            VerificationBadge(response.verify.overallConfidence, strings)
        }
    }

    if (response.answerSpans.isNotEmpty()) {
        TextSpansView(
            spans = response.answerSpans,
            textStyle = MaterialTheme.typography.titleMedium,
            mathFontSize = 22.sp,
            textColor = MaterialTheme.colorScheme.onSurface,
        )
    } else {
        Text(
            text = response.answer,
            style = MaterialTheme.typography.titleMedium,
            color = MaterialTheme.colorScheme.onSurface,
        )
    }
    LiveAnswerMetadata(response = response, strings = strings)
    if (onApplyActionHint != null && response.availableActions.isNotEmpty()) {
        ActionHintChips(
            actions = response.availableActions,
            isStale = isStale,
            onApplyActionHint = onApplyActionHint,
        )
    }
}

@OptIn(ExperimentalLayoutApi::class)
@Composable
private fun ActionHintChips(
    actions: List<ActionHintDto>,
    isStale: Boolean,
    onApplyActionHint: (ActionHintDto) -> Unit,
) {
    FlowRow(horizontalArrangement = Arrangement.spacedBy(8.dp)) {
        actions.forEach { action ->
            FilterChip(
                selected = action.active,
                enabled = !isStale,
                onClick = { onApplyActionHint(action) },
                label = { Text(action.label) },
            )
        }
    }
}

@Composable
private fun LiveAnswerMetadata(
    response: SolveResponse,
    strings: UiStrings,
) {
    if (response.alternativeFormSpans.isNotEmpty()) {
        val joined = buildList {
            add(TextSpanDto.Text("${strings.alternateForms}: "))
            response.alternativeFormSpans.forEachIndexed { idx, form ->
                if (idx > 0) add(TextSpanDto.Text("  ·  "))
                addAll(form)
            }
        }
        TextSpansView(
            spans = joined,
            textStyle = MaterialTheme.typography.bodyMedium,
            mathFontSize = 16.sp,
            textColor = MaterialTheme.colorScheme.onSurfaceVariant,
            showDiffHighlights = false,
        )
    } else if (response.alternativeForms.isNotEmpty()) {
        Text(
            text = "${strings.alternateForms}: ${response.alternativeForms.joinToString("  ·  ")}",
            style = MaterialTheme.typography.bodyMedium,
            color = MaterialTheme.colorScheme.onSurfaceVariant,
        )
    }
    if (response.domainSpans.isNotEmpty()) {
        TextSpansView(
            spans = listOf(TextSpanDto.Text("${strings.domainLabel}: ")) + response.domainSpans,
            textStyle = MaterialTheme.typography.bodyMedium,
            mathFontSize = 15.sp,
            textColor = MaterialTheme.colorScheme.onSurfaceVariant,
            showDiffHighlights = false,
        )
    } else if (response.domain.isNotBlank()) {
        Text(
            text = "${strings.domainLabel}: ${response.domain}",
            style = MaterialTheme.typography.bodyMedium,
            color = MaterialTheme.colorScheme.onSurfaceVariant,
        )
    }
    if (response.verify.confidenceLabel.isNotBlank()) {
        Text(
            text = response.verify.confidenceLabel,
            style = MaterialTheme.typography.labelMedium,
            color = MaterialTheme.colorScheme.primary,
        )
    }
    val methodCount = maxOf(response.alternativeEligibleCount, 1 + response.alternatives.size)
    if (methodCount > 1) {
        Text(
            text = strings.methodsAvailable(methodCount),
            style = MaterialTheme.typography.labelMedium,
            color = MaterialTheme.colorScheme.primary,
        )
    }
}

@OptIn(ExperimentalLayoutApi::class)
@Composable
private fun LiveErrorBody(
    response: SolveResponse,
    selectedTargetVar: String?,
    isStale: Boolean,
    strings: UiStrings,
    onSelectTargetVar: (String) -> Unit,
    onApplyActionHint: ((ActionHintDto) -> Unit)?,
) {
    val err = response.error
    val candidates = remember(err) { err?.extractCandidateVariables().orEmpty() }
    Text(
        text = err?.message.orEmpty(),
        style = MaterialTheme.typography.bodyLarge,
        color = MaterialTheme.colorScheme.onSurface,
    )
    if (candidates.isNotEmpty()) {
        Text(
            text = strings.solveForVar,
            style = MaterialTheme.typography.labelLarge,
            color = MaterialTheme.colorScheme.onSurfaceVariant,
        )
        FlowRow(horizontalArrangement = Arrangement.spacedBy(8.dp)) {
            candidates.forEach { variable ->
                FilterChip(
                    selected = selectedTargetVar == variable,
                    enabled = !isStale,
                    onClick = { onSelectTargetVar(variable) },
                    label = { Text(variable, fontWeight = FontWeight.SemiBold) },
                )
            }
        }
    }
    if (onApplyActionHint != null && response.availableActions.isNotEmpty()) {
        ActionHintChips(
            actions = response.availableActions,
            isStale = isStale,
            onApplyActionHint = onApplyActionHint,
        )
    }
}

@Composable
fun VerificationBadge(
    confidence: String,
    strings: UiStrings,
) {
    val isProved = confidence == "proved"
    val container = if (isProved) {
        MaterialTheme.colorScheme.tertiaryContainer
    } else {
        MaterialTheme.colorScheme.secondaryContainer
    }
    val content = if (isProved) {
        MaterialTheme.colorScheme.onTertiaryContainer
    } else {
        MaterialTheme.colorScheme.onSecondaryContainer
    }

    Row(
        verticalAlignment = Alignment.CenterVertically,
        horizontalArrangement = Arrangement.spacedBy(4.dp),
        modifier = Modifier
            .clip(RoundedCornerShape(999.dp))
            .background(container)
            .padding(horizontal = 8.dp, vertical = 3.dp),
    ) {
        Icon(
            imageVector = RustMathIcons.Verified,
            contentDescription = null,
            tint = content,
            modifier = Modifier.size(14.dp),
        )
        Text(
            text = if (isProved) strings.verifiedProved else strings.verifiedNumeric,
            style = MaterialTheme.typography.labelMedium,
            color = content,
        )
    }
}
