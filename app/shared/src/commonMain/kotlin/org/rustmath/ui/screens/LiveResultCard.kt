package org.rustmath.ui.screens

import androidx.compose.animation.animateContentSize
import androidx.compose.animation.core.VisibilityThreshold
import androidx.compose.foundation.background
import androidx.compose.foundation.clickable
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
import androidx.compose.foundation.shape.CircleShape
import androidx.compose.material3.ExperimentalMaterial3Api
import androidx.compose.material3.FilterChip
import androidx.compose.material3.Icon
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.PlainTooltip
import androidx.compose.material3.Surface
import androidx.compose.material3.Text
import androidx.compose.material3.TooltipAnchorPosition
import androidx.compose.material3.TooltipBox
import androidx.compose.material3.TooltipDefaults
import androidx.compose.material3.rememberTooltipState
import androidx.compose.runtime.Composable
import androidx.compose.runtime.remember
import androidx.compose.runtime.rememberCoroutineScope
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.draw.clip
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.text.font.FontWeight
import androidx.compose.ui.unit.IntSize
import androidx.compose.ui.unit.dp
import androidx.compose.ui.unit.sp
import kotlinx.coroutines.launch
import org.rustmath.model.ActionHintDto
import org.rustmath.model.ErrorCodeDto
import org.rustmath.model.SolveResponse
import org.rustmath.model.TextSpanDto
import org.rustmath.model.extractCandidateVariables
import org.rustmath.ui.glass.opticalGlassChrome
import org.rustmath.ui.i18n.UiStrings
import org.rustmath.ui.icons.RustMathIcons
import org.rustmath.ui.math.TextSpansView
import org.rustmath.ui.motion.FluidMotion
import org.rustmath.ui.motion.LocalMotionScale
import org.rustmath.ui.motion.pressBounce
import org.rustmath.ui.motion.rememberFluidHaptics
import org.rustmath.ui.theme.FluidShapes
import org.rustmath.ui.theme.LocalIsDarkTheme
import org.rustmath.ui.theme.LocalSemanticColors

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
        isOk -> LocalSemanticColors.current.success.ink
        response.error?.code == ErrorCodeDto.NEEDS_ASSUMPTION -> LocalSemanticColors.current.warning.ink
        else -> MaterialTheme.colorScheme.error
    }

    val motionScale = LocalMotionScale.current
    val darkTheme = LocalIsDarkTheme.current
    val cardTint = MaterialTheme.colorScheme.surfaceContainerLow.copy(alpha = if (darkTheme) 0.90f else 0.96f)
    // Preserve M3 Surface content-color scoping & TalkBack traversal group while drawing optical glass chrome.
    Surface(
        shape = FluidShapes.CardCompact,
        color = Color.Transparent,
        contentColor = MaterialTheme.colorScheme.onSurface,
        // Result changes morph height with a spring instead of jumping; the keyboard below is unaffected.
        modifier = modifier
            .fillMaxWidth()
            .animateContentSize(FluidMotion.Morph.spec(motionScale, IntSize.VisibilityThreshold)),
    ) {
        Row(
            modifier = Modifier
                .height(IntrinsicSize.Min)
                .opticalGlassChrome(FluidShapes.CardCompact, cardTint, darkTheme, clip = false),
        ) {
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
    Text(
        text = strings.answerLabel,
        style = MaterialTheme.typography.labelLarge,
        color = MaterialTheme.colorScheme.onSurfaceVariant,
    )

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
    val haptics = rememberFluidHaptics()
    FlowRow(horizontalArrangement = Arrangement.spacedBy(8.dp)) {
        actions.forEach { action ->
            FilterChip(
                selected = action.active,
                enabled = !isStale,
                onClick = { haptics.tick(); onApplyActionHint(action) },
                modifier = Modifier.pressBounce(enabled = !isStale),
                label = { Text(action.label) },
                trailingIcon = if (action.active) {
                    {
                        Icon(
                            imageVector = RustMathIcons.Close,
                            contentDescription = null,
                            modifier = Modifier.size(16.dp),
                        )
                    }
                } else {
                    null
                },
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
    val methodCount = maxOf(response.alternativeEligibleCount, 1 + response.alternatives.size)
    if (methodCount > 1) {
        Text(
            text = strings.methodsAvailable(methodCount),
            style = MaterialTheme.typography.labelMedium,
            color = MaterialTheme.colorScheme.onSurfaceVariant,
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
    val haptics = rememberFluidHaptics()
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
                    onClick = { haptics.tick(); onSelectTargetVar(variable) },
                    modifier = Modifier.pressBounce(enabled = !isStale),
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

/**
 * Discreet verification icon at the end of a solution showing proof status and step count
 * inside a Material 3 tooltip on tap, long-press, or hover.
 */
@OptIn(ExperimentalMaterial3Api::class)
@Composable
fun VerificationTooltipIcon(
    confidence: String,
    confidenceLabel: String,
    verifiedStepCount: Int,
    strings: UiStrings,
    modifier: Modifier = Modifier,
) {
    val tooltipText = buildList {
        val status = confidenceLabel.ifBlank {
            if (confidence == "numeric") strings.verifiedNumeric else strings.verifiedProved
        }
        if (status.isNotBlank()) add(status)
        if (verifiedStepCount > 0) add(strings.verifiedStepsCount(verifiedStepCount))
    }.joinToString(" · ")
    if (tooltipText.isBlank()) return

    val tooltipState = rememberTooltipState(isPersistent = false)
    val scope = rememberCoroutineScope()
    val tint = MaterialTheme.colorScheme.onSurfaceVariant.copy(alpha = 0.65f)

    TooltipBox(
        positionProvider = TooltipDefaults.rememberTooltipPositionProvider(TooltipAnchorPosition.Above),
        tooltip = {
            PlainTooltip {
                Text(text = tooltipText, style = MaterialTheme.typography.bodySmall)
            }
        },
        state = tooltipState,
        modifier = modifier,
    ) {
        Box(
            contentAlignment = Alignment.Center,
            modifier = Modifier
                .size(28.dp)
                .clip(CircleShape)
                .clickable { scope.launch { tooltipState.show() } },
        ) {
            Icon(
                imageVector = RustMathIcons.Verified,
                contentDescription = tooltipText,
                tint = tint,
                modifier = Modifier.size(16.dp),
            )
        }
    }
}
