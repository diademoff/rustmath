package org.rustmath.ui.screens.steps

import androidx.compose.foundation.BorderStroke
import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.Row
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.padding
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Surface
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.graphics.graphicsLayer
import androidx.compose.ui.semantics.heading
import androidx.compose.ui.semantics.semantics
import androidx.compose.ui.text.font.FontWeight
import org.rustmath.model.TextSpanDto
import org.rustmath.ui.components.CloseIconButton
import org.rustmath.ui.components.DomainLine
import org.rustmath.ui.components.leadingAccent
import org.rustmath.ui.i18n.UiStrings
import org.rustmath.ui.math.TextSpansView
import org.rustmath.ui.motion.FluidMotion
import org.rustmath.ui.motion.PRESS_SCALE_ROW
import org.rustmath.ui.motion.lazyAnimateFloatAsState
import org.rustmath.ui.motion.pressBounce
import org.rustmath.ui.motion.rememberFluidHaptics
import org.rustmath.ui.screens.VerificationTooltipIcon
import org.rustmath.ui.theme.FluidElevation
import org.rustmath.ui.theme.FluidEmphasis
import org.rustmath.ui.theme.FluidShapes
import org.rustmath.ui.theme.FluidSize
import org.rustmath.ui.theme.FluidSpacing
import org.rustmath.ui.theme.MathTextSize
import org.rustmath.ui.theme.guidedEmphasis

/**
 * Bottom Solution block anchored at the end of the vertical derivation spine.
 *
 * Shares the accent and card style of the input screen’s live result.
 */
@Composable
internal fun SolutionFooterRow(
    answer: String,
    answerSpans: List<TextSpanDto>,
    alternativeForms: List<String>,
    domain: String,
    verified: Boolean,
    confidence: String,
    confidenceLabel: String,
    verifiedStepCount: Int,
    isSpotlighted: Boolean,
    isDimmed: Boolean,
    strings: UiStrings,
    onClick: () -> Unit,
    onDismissSpotlight: () -> Unit,
    modifier: Modifier = Modifier,
    alternativeFormSpans: List<List<TextSpanDto>> = emptyList(),
    domainSpans: List<TextSpanDto> = emptyList(),
) {
    val scheme = MaterialTheme.colorScheme
    val haptics = rememberFluidHaptics()
    val spotlight = lazyAnimateFloatAsState(if (isSpotlighted) 1f else 0f, FluidMotion.Morph)
    val selectWithCue = { haptics.tick(); onClick() }

    Box(
        modifier = modifier
            .fillMaxWidth()
            .padding(horizontal = FluidSpacing.Screen, vertical = FluidSpacing.Medium),
    ) {
        Surface(
            onClick = selectWithCue,
            enabled = !isSpotlighted,
            shape = FluidShapes.CardCompact,
            color = scheme.surfaceContainerLow,
            border = if (isSpotlighted) BorderStroke(FluidSize.Hairline, scheme.primary.copy(alpha = FluidEmphasis.Border)) else null,
            modifier = Modifier
                .fillMaxWidth()
                .graphicsLayer {
                    shape = FluidShapes.CardCompact
                    clip = true
                    shadowElevation = FluidElevation.Raised.toPx() * spotlight.value.coerceIn(0f, 1f)
                }
                .guidedEmphasis(isDimmed)
                .pressBounce(enabled = !isSpotlighted, pressedScale = PRESS_SCALE_ROW),
        ) {
            Column(
                verticalArrangement = Arrangement.spacedBy(FluidSpacing.Small),
                modifier = Modifier
                    .fillMaxWidth()
                    .leadingAccent { scheme.primary }
                    .padding(start = FluidSpacing.Standard, end = if (isSpotlighted) FluidSpacing.Small else FluidSpacing.Standard, top = FluidSpacing.Standard, bottom = FluidSpacing.Standard),
            ) {
                Row(
                    verticalAlignment = Alignment.CenterVertically,
                    horizontalArrangement = Arrangement.SpaceBetween,
                    modifier = Modifier.fillMaxWidth(),
                ) {
                    Text(
                        text = strings.solutionLabel,
                        modifier = Modifier.weight(1f, fill = false).semantics { heading() },
                        style = MaterialTheme.typography.titleMedium,
                        fontWeight = FontWeight.SemiBold,
                        color = scheme.primary,
                    )
                    if (isSpotlighted) {
                        CloseIconButton(strings.closeStepLabel, onDismissSpotlight)
                    }
                }

                val hasMathAnswer = answerSpans.any { it is TextSpanDto.Math }
                val proseLen = answerSpans.filterIsInstance<TextSpanDto.Text>().sumOf { it.text.length }
                val isMixedProseAnswer = hasMathAnswer && proseLen > 20
                val isLongProse = !hasMathAnswer && (answer.length > 24 || proseLen > 24)
                when {
                    isMixedProseAnswer -> TextSpansView(
                        spans = answerSpans,
                        textStyle = MaterialTheme.typography.titleMedium,
                        mathFontSize = MathTextSize.Explanation,
                        textColor = scheme.onSurface,
                        mathFontWeight = FontWeight.SemiBold,
                    )
                    hasMathAnswer -> TextSpansView(
                        spans = answerSpans,
                        textStyle = MaterialTheme.typography.headlineMedium,
                        mathFontSize = MathTextSize.Answer,
                        textColor = scheme.onSurface,
                        mathFontWeight = FontWeight.Bold,
                    )
                    answerSpans.isNotEmpty() -> TextSpansView(
                        spans = answerSpans,
                        textStyle = if (isLongProse) MaterialTheme.typography.titleLarge else MaterialTheme.typography.headlineMedium,
                        mathFontSize = if (isLongProse) MathTextSize.Step else MathTextSize.Answer,
                        textColor = scheme.onSurface,
                        mathFontWeight = FontWeight.Bold,
                    )
                    else -> Text(
                        text = answer,
                        style = if (isLongProse) MaterialTheme.typography.titleLarge else MaterialTheme.typography.headlineMedium,
                        fontWeight = FontWeight.Bold,
                        color = scheme.onSurface,
                    )
                }

                if (alternativeFormSpans.isNotEmpty() || alternativeForms.isNotEmpty()) {
                    Column(verticalArrangement = Arrangement.spacedBy(FluidSpacing.Tight)) {
                        Text(
                            text = strings.alternateForms,
                            style = MaterialTheme.typography.labelMedium,
                            color = scheme.primary,
                        )
                        if (alternativeFormSpans.isNotEmpty()) {
                            val joined = buildList {
                                alternativeFormSpans.forEachIndexed { idx, form ->
                                    if (idx > 0) add(TextSpanDto.Text("  |  "))
                                    addAll(form)
                                }
                            }
                            TextSpansView(
                                spans = joined,
                                textStyle = MaterialTheme.typography.bodyLarge,
                                mathFontSize = MathTextSize.Explanation,
                                textColor = scheme.onSurface,
                                showDiffHighlights = false,
                            )
                        } else {
                            Text(
                                text = alternativeForms.joinToString("  |  "),
                                style = MaterialTheme.typography.bodyLarge,
                                color = scheme.onSurface,
                            )
                        }
                    }
                }

                val hasDomain = domainSpans.isNotEmpty() || domain.isNotBlank()
                val showVerifiedIcon = verified && (confidence.isNotBlank() || confidenceLabel.isNotBlank() || verifiedStepCount > 0)
                if (hasDomain || showVerifiedIcon) {
                    Row(
                        verticalAlignment = Alignment.CenterVertically,
                        horizontalArrangement = Arrangement.SpaceBetween,
                        modifier = Modifier.fillMaxWidth(),
                    ) {
                        Box(modifier = Modifier.weight(1f)) {
                            DomainLine(domain, domainSpans, strings)
                        }
                        if (showVerifiedIcon) {
                            VerificationTooltipIcon(
                                confidence = confidence,
                                confidenceLabel = confidenceLabel,
                                verifiedStepCount = verifiedStepCount,
                                strings = strings,
                            )
                        }
                    }
                }
            }
        }
    }
}
