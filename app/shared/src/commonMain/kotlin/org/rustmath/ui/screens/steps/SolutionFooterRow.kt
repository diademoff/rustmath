package org.rustmath.ui.screens.steps

import androidx.compose.foundation.BorderStroke
import androidx.compose.foundation.background
import androidx.compose.foundation.clickable
import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.IntrinsicSize
import androidx.compose.foundation.layout.Row
import androidx.compose.foundation.layout.fillMaxHeight
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.height
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.size
import androidx.compose.foundation.layout.width
import androidx.compose.material3.Icon
import androidx.compose.material3.IconButton
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Surface
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.draw.clip
import androidx.compose.ui.graphics.graphicsLayer
import androidx.compose.ui.text.font.FontWeight
import androidx.compose.ui.unit.dp
import androidx.compose.ui.unit.sp
import org.rustmath.model.TextSpanDto
import org.rustmath.ui.MathScroll
import org.rustmath.ui.i18n.UiStrings
import org.rustmath.ui.icons.RustMathIcons
import org.rustmath.ui.math.TextSpansView
import org.rustmath.ui.motion.FluidMotion
import org.rustmath.ui.motion.PRESS_SCALE_ROW
import org.rustmath.ui.motion.lazyAnimateFloatAsState
import org.rustmath.ui.motion.pressBounce
import org.rustmath.ui.motion.rememberFluidHaptics
import org.rustmath.ui.screens.VerificationTooltipIcon
import org.rustmath.ui.theme.FluidShapes
import org.rustmath.ui.theme.guidedEmphasis

/**
 * Bottom Solution block anchored at the end of the vertical derivation spine.
 *
 * Uses the same Material 3 surface (`14.dp`, `surfaceContainerLow`) and `4.dp` primary left
 * accent bar as `LiveResultCard` for organic visual continuity across screens.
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
            .padding(horizontal = 12.dp, vertical = 12.dp),
    ) {
        Surface(
            shape = FluidShapes.CardCompact,
            color = scheme.surfaceContainerLow,
            border = if (isSpotlighted) BorderStroke(1.dp, scheme.primary.copy(alpha = 0.45f)) else null,
            modifier = Modifier
                .fillMaxWidth()
                .graphicsLayer {
                    shape = FluidShapes.CardCompact
                    clip = true
                    shadowElevation = 4.dp.toPx() * spotlight.value.coerceIn(0f, 1f)
                }
                .guidedEmphasis(isDimmed)
                .pressBounce(enabled = !isSpotlighted, pressedScale = PRESS_SCALE_ROW)
                .clickable(enabled = !isSpotlighted, onClick = selectWithCue),
        ) {
            Row(modifier = Modifier.height(IntrinsicSize.Min)) {
                Box(
                    modifier = Modifier
                        .width(4.dp)
                        .fillMaxHeight()
                        .background(scheme.primary),
                )
                Column(
                    verticalArrangement = Arrangement.spacedBy(8.dp),
                    modifier = Modifier
                        .fillMaxWidth()
                        .padding(start = 16.dp, end = if (isSpotlighted) 6.dp else 16.dp, top = 14.dp, bottom = 16.dp),
                ) {
                    Row(
                        verticalAlignment = Alignment.CenterVertically,
                        horizontalArrangement = Arrangement.SpaceBetween,
                        modifier = Modifier.fillMaxWidth(),
                    ) {
                        Text(
                            text = strings.solutionLabel,
                            style = MaterialTheme.typography.titleMedium,
                            fontWeight = FontWeight.SemiBold,
                            color = scheme.primary,
                        )
                        if (isSpotlighted) {
                            IconButton(
                                onClick = onDismissSpotlight,
                                modifier = Modifier.size(40.dp),
                            ) {
                                Icon(
                                    imageVector = RustMathIcons.Close,
                                    contentDescription = strings.closeStepLabel,
                                    tint = scheme.onSurfaceVariant,
                                    modifier = Modifier.size(18.dp),
                                )
                            }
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
                            mathFontSize = 18.sp,
                            textColor = scheme.onSurface,
                            mathFontWeight = FontWeight.SemiBold,
                        )
                        hasMathAnswer -> MathScroll {
                            TextSpansView(
                                scrollMath = false,
                                spans = answerSpans,
                                textStyle = MaterialTheme.typography.headlineMedium,
                                mathFontSize = 26.sp,
                                textColor = scheme.onSurface,
                                mathFontWeight = FontWeight.Bold,
                            )
                        }
                        answerSpans.isNotEmpty() -> TextSpansView(
                            spans = answerSpans,
                            textStyle = if (isLongProse) MaterialTheme.typography.titleLarge else MaterialTheme.typography.headlineMedium,
                            mathFontSize = if (isLongProse) 20.sp else 26.sp,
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
                        Column(verticalArrangement = Arrangement.spacedBy(2.dp)) {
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
                                    mathFontSize = 18.sp,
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
                                if (domainSpans.isNotEmpty()) {
                                    TextSpansView(
                                        spans = listOf(TextSpanDto.Text("${strings.domainLabel}: ")) + domainSpans,
                                        textStyle = MaterialTheme.typography.bodyMedium,
                                        mathFontSize = 15.sp,
                                        textColor = scheme.onSurfaceVariant,
                                        showDiffHighlights = false,
                                    )
                                } else if (domain.isNotBlank()) {
                                    Text(
                                        text = "${strings.domainLabel}: $domain",
                                        style = MaterialTheme.typography.bodyMedium,
                                        color = scheme.onSurfaceVariant,
                                    )
                                }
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

        if (isDimmed) {
            Box(
                modifier = Modifier
                    .matchParentSize()
                    .clip(FluidShapes.CardCompact)
                    .clickable(onClick = selectWithCue),
            )
        }
    }
}
