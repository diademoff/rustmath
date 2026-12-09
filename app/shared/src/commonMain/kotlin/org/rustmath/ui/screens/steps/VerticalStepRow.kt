package org.rustmath.ui.screens.steps

import androidx.compose.animation.Crossfade
import androidx.compose.animation.animateColorAsState
import androidx.compose.animation.animateContentSize
import androidx.compose.animation.core.animateDpAsState
import androidx.compose.animation.core.animateFloatAsState
import androidx.compose.animation.core.tween
import androidx.compose.foundation.BorderStroke
import androidx.compose.foundation.background
import androidx.compose.foundation.clickable
import androidx.compose.foundation.horizontalScroll
import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.Row
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.size
import androidx.compose.foundation.rememberScrollState
import androidx.compose.foundation.shape.RoundedCornerShape
import androidx.compose.material3.HorizontalDivider
import androidx.compose.material3.Icon
import androidx.compose.material3.IconButton
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Surface
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.runtime.getValue
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.semantics.Role
import androidx.compose.ui.semantics.semantics
import androidx.compose.ui.semantics.stateDescription
import androidx.compose.ui.text.font.FontWeight
import androidx.compose.ui.unit.dp
import androidx.compose.ui.unit.sp
import org.rustmath.model.StepCardDto
import org.rustmath.ui.i18n.UiStrings
import org.rustmath.ui.icons.RustMathIcons
import org.rustmath.ui.math.DisplayFormulaView
import org.rustmath.ui.math.TextSpansView

/**
 * One flat divider-separated row on the vertical derivation spine.
 *
 * Keeps a single stable top formula header mounted across collapsed and expanded states while
 * smoothly animating only the body below it via [animateContentSize], preventing double-stack
 * height spikes or zero-height collapses when transitioning between adjacent steps.
 */
@Composable
internal fun VerticalStepRow(
    row: VerticalStepRowModel,
    isExpanded: Boolean,
    isDimmed: Boolean,
    activeSlideIndex: Int,
    hasNextMainStep: Boolean,
    showCloseButton: Boolean,
    strings: UiStrings,
    onExpand: () -> Unit,
    onCollapse: () -> Unit,
    onSelectSlide: (Int) -> Unit,
    onAdvancePastLastSlide: () -> Unit,
    onOpenWhy: (StepCardDto) -> Unit,
    onOpenDrilldown: (StepDrilldownTarget) -> Unit,
    modifier: Modifier = Modifier,
) {
    val scheme = MaterialTheme.colorScheme
    val animSpec = tween<androidx.compose.ui.unit.Dp>(240, easing = M3EmphasizedEasing)
    val elevation by animateDpAsState(if (isExpanded) 3.dp else 0.dp, animSpec, label = "step_elevation")
    val horizontalInset by animateDpAsState(if (isExpanded) 8.dp else 0.dp, animSpec, label = "step_h_inset")
    val verticalInset by animateDpAsState(if (isExpanded) 4.dp else 0.dp, animSpec, label = "step_v_inset")
    val cornerRadius by animateDpAsState(if (isExpanded) 16.dp else 0.dp, animSpec, label = "step_corner")
    val dividerAlpha by animateFloatAsState(if (isExpanded) 0f else 0.45f, tween(200), label = "step_divider")
    val borderAlpha by animateFloatAsState(if (isExpanded) 0.45f else 0f, tween(220), label = "step_border")
    val containerColor by animateColorAsState(
        targetValue = if (isExpanded) scheme.surfaceContainerLowest else scheme.background,
        animationSpec = tween(220),
        label = "step_surface",
    )
    val scrimColor by animateColorAsState(
        targetValue = if (isDimmed) scheme.background.copy(alpha = 0.62f) else Color.Transparent,
        animationSpec = tween(240),
        label = "step_scrim",
    )

    val safeSlide = activeSlideIndex.coerceIn(0, row.slides.lastIndex.coerceAtLeast(0))
    val currentSlide = row.slides[safeSlide]

    Box(
        modifier = modifier
            .fillMaxWidth()
            .padding(horizontal = horizontalInset, vertical = verticalInset),
    ) {
        Surface(
            shape = RoundedCornerShape(cornerRadius),
            color = containerColor,
            shadowElevation = elevation,
            border = BorderStroke(1.dp, scheme.outlineVariant.copy(alpha = borderAlpha)),
            modifier = Modifier.fillMaxWidth(),
        ) {
            Column(
                modifier = Modifier
                    .fillMaxWidth()
                    .then(
                        if (!isExpanded && row.isExpandable) {
                            Modifier
                                .clickable(
                                    role = Role.Button,
                                    onClickLabel = strings.expandStepLabel,
                                    onClick = onExpand,
                                )
                                .semantics { stateDescription = strings.expandStepLabel }
                        } else {
                            Modifier
                        },
                    ),
            ) {
                StepRowHeader(
                    row = row,
                    slide = currentSlide,
                    isExpanded = isExpanded,
                    showCloseButton = showCloseButton,
                    strings = strings,
                    onCollapse = onCollapse,
                )

                Box(
                    modifier = Modifier
                        .fillMaxWidth()
                        .animateContentSize(animationSpec = tween(240, easing = M3EmphasizedEasing)),
                ) {
                    if (!isExpanded) {
                        CollapsedStepDescription(row = row)
                    } else {
                        StepTransitionBodyPane(
                            row = row,
                            activeSlideIndex = safeSlide,
                            hasNextMainStep = hasNextMainStep,
                            strings = strings,
                            onSelectSlide = onSelectSlide,
                            onAdvancePastLastSlide = onAdvancePastLastSlide,
                            onOpenWhy = onOpenWhy,
                            onOpenDrilldown = onOpenDrilldown,
                        )
                    }
                }

                HorizontalDivider(
                    thickness = 1.dp,
                    color = scheme.outlineVariant.copy(alpha = dividerAlpha),
                    modifier = Modifier.padding(horizontal = 16.dp),
                )
            }
        }

        if (isDimmed) {
            Box(
                modifier = Modifier
                    .matchParentSize()
                    .background(scrimColor)
                    .clickable(
                        role = Role.Button,
                        onClickLabel = strings.expandStepLabel,
                        onClick = onExpand,
                    ),
            )
        }
    }
}

@Composable
private fun StepRowHeader(
    row: VerticalStepRowModel,
    slide: StepSlide,
    isExpanded: Boolean,
    showCloseButton: Boolean,
    strings: UiStrings,
    onCollapse: () -> Unit,
) {
    val scheme = MaterialTheme.colorScheme
    val fontSize = if (row.isInitialProblem) 22.sp else 20.sp
    val weight = if (row.isInitialProblem) FontWeight.Bold else FontWeight.Normal
    val display = if (isExpanded) slide.beforeDisplay else row.collapsedDisplay
    val text = if (isExpanded) slide.beforeText else row.collapsedText

    Row(
        verticalAlignment = Alignment.Top,
        horizontalArrangement = Arrangement.spacedBy(8.dp),
        modifier = Modifier
            .fillMaxWidth()
            .padding(start = 16.dp, end = 8.dp, top = 14.dp),
    ) {
        Box(
            modifier = Modifier
                .weight(1f)
                .padding(top = 4.dp)
                .horizontalScroll(rememberScrollState()),
        ) {
            Crossfade(
                targetState = Triple(display, text, isExpanded),
                animationSpec = tween(180),
                label = "step_header_formula",
            ) { (node, rawText, expanded) ->
                when {
                    node != null -> DisplayFormulaView(
                        node = node,
                        fontSize = fontSize,
                        textColor = scheme.onSurface,
                        fontWeight = weight,
                        showDiffHighlights = expanded,
                    )
                    rawText.isNotBlank() -> Text(
                        text = rawText,
                        fontSize = fontSize,
                        fontWeight = weight,
                        color = scheme.onSurface,
                    )
                    !expanded && row.collapsedSummarySpans.isNotEmpty() -> TextSpansView(
                        spans = row.collapsedSummarySpans,
                        textStyle = MaterialTheme.typography.titleMedium,
                        mathFontSize = fontSize,
                        textColor = scheme.onSurface,
                        showDiffHighlights = false,
                    )
                    expanded && !slide.isConclusion && slide.summarySpans.isNotEmpty() -> TextSpansView(
                        spans = slide.summarySpans,
                        textStyle = MaterialTheme.typography.titleMedium,
                        mathFontSize = fontSize,
                        textColor = scheme.onSurface,
                    )
                }
            }
        }
        Box(
            contentAlignment = Alignment.Center,
            modifier = Modifier.size(44.dp),
        ) {
            when {
                isExpanded && showCloseButton -> IconButton(onClick = onCollapse, modifier = Modifier.size(44.dp)) {
                    Icon(
                        imageVector = RustMathIcons.Close,
                        contentDescription = strings.closeStepLabel,
                        tint = scheme.onSurfaceVariant,
                        modifier = Modifier.size(20.dp),
                    )
                }
                !isExpanded && row.isExpandable -> Icon(
                    imageVector = RustMathIcons.ChevronDown,
                    contentDescription = strings.expandStepLabel,
                    tint = scheme.primary,
                    modifier = Modifier.size(20.dp),
                )
            }
        }
    }
}

@Composable
private fun CollapsedStepDescription(row: VerticalStepRowModel) {
    val scheme = MaterialTheme.colorScheme
    Box(
        modifier = Modifier
            .fillMaxWidth()
            .padding(start = 16.dp, end = 20.dp, top = 4.dp, bottom = 14.dp),
    ) {
        if (row.collapsedDescriptionSpans.isNotEmpty()) {
            TextSpansView(
                spans = row.collapsedDescriptionSpans,
                textStyle = MaterialTheme.typography.bodyLarge,
                mathFontSize = 15.sp,
                textColor = scheme.onSurfaceVariant,
                showDiffHighlights = false,
            )
        } else if (row.collapsedDescriptionText.isNotBlank()) {
            Text(
                text = row.collapsedDescriptionText,
                style = MaterialTheme.typography.bodyLarge,
                color = scheme.onSurfaceVariant,
            )
        }
    }
}
