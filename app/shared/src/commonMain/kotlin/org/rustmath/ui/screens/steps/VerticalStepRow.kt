package org.rustmath.ui.screens.steps

import androidx.compose.animation.AnimatedVisibility
import androidx.compose.animation.animateColorAsState
import androidx.compose.animation.core.animateDpAsState
import androidx.compose.animation.core.tween
import androidx.compose.animation.expandVertically
import androidx.compose.animation.fadeIn
import androidx.compose.animation.fadeOut
import androidx.compose.animation.shrinkVertically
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
 * When collapsed, displays the monochrome step equation, muted summary description, and a
 * trailing expand chevron. When expanded, elevates into a Material 3 tonal surface container
 * showing [StepTransitionPane], while non-active sibling rows soften under a tonal scrim.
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
    val elevation by animateDpAsState(
        targetValue = if (isExpanded) 3.dp else 0.dp,
        animationSpec = tween(240, easing = M3EmphasizedEasing),
        label = "step_elevation",
    )
    val horizontalInset by animateDpAsState(
        targetValue = if (isExpanded) 8.dp else 0.dp,
        animationSpec = tween(240, easing = M3EmphasizedEasing),
        label = "step_inset",
    )
    val cornerRadius by animateDpAsState(
        targetValue = if (isExpanded) 16.dp else 0.dp,
        animationSpec = tween(240, easing = M3EmphasizedEasing),
        label = "step_corner",
    )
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

    Box(
        modifier = modifier
            .fillMaxWidth()
            .padding(horizontal = horizontalInset, vertical = if (isExpanded) 4.dp else 0.dp),
    ) {
        Surface(
            shape = RoundedCornerShape(cornerRadius),
            color = containerColor,
            shadowElevation = elevation,
            border = if (isExpanded) BorderStroke(1.dp, scheme.outlineVariant.copy(alpha = 0.45f)) else null,
            modifier = Modifier.fillMaxWidth(),
        ) {
            Column(modifier = Modifier.fillMaxWidth()) {
                if (!isExpanded) {
                    CollapsedStepContent(
                        row = row,
                        strings = strings,
                        onExpand = onExpand,
                    )
                }

                AnimatedVisibility(
                    visible = isExpanded,
                    enter = expandVertically(tween(260, easing = M3EmphasizedEasing)) + fadeIn(tween(200)),
                    exit = shrinkVertically(tween(220, easing = M3EmphasizedEasing)) + fadeOut(tween(150)),
                ) {
                    StepTransitionPane(
                        row = row,
                        activeSlideIndex = activeSlideIndex,
                        hasNextMainStep = hasNextMainStep,
                        showCloseButton = showCloseButton,
                        strings = strings,
                        onCollapse = onCollapse,
                        onSelectSlide = onSelectSlide,
                        onAdvancePastLastSlide = onAdvancePastLastSlide,
                        onOpenWhy = onOpenWhy,
                        onOpenDrilldown = onOpenDrilldown,
                    )
                }

                if (!isExpanded) {
                    HorizontalDivider(
                        thickness = 1.dp,
                        color = scheme.outlineVariant.copy(alpha = 0.45f),
                        modifier = Modifier.padding(horizontal = 16.dp),
                    )
                }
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
private fun CollapsedStepContent(
    row: VerticalStepRowModel,
    strings: UiStrings,
    onExpand: () -> Unit,
) {
    val scheme = MaterialTheme.colorScheme
    val fontSize = if (row.isInitialProblem) 22.sp else 20.sp
    val weight = if (row.isInitialProblem) FontWeight.Bold else FontWeight.Normal

    Row(
        verticalAlignment = Alignment.Top,
        horizontalArrangement = Arrangement.spacedBy(8.dp),
        modifier = Modifier
            .fillMaxWidth()
            .clickable(
                enabled = row.isExpandable,
                role = Role.Button,
                onClickLabel = strings.expandStepLabel,
                onClick = onExpand,
            )
            .semantics {
                stateDescription = strings.expandStepLabel
            }
            .padding(start = 16.dp, end = 12.dp, top = 16.dp, bottom = 14.dp),
    ) {
        Column(
            verticalArrangement = Arrangement.spacedBy(8.dp),
            modifier = Modifier.weight(1f),
        ) {
            Box(Modifier.horizontalScroll(rememberScrollState())) {
                when {
                    row.collapsedDisplay != null -> DisplayFormulaView(
                        node = row.collapsedDisplay,
                        fontSize = fontSize,
                        textColor = scheme.onSurface,
                        fontWeight = weight,
                        showDiffHighlights = false,
                    )
                    row.collapsedText.isNotBlank() -> Text(
                        text = row.collapsedText,
                        fontSize = fontSize,
                        fontWeight = weight,
                        color = scheme.onSurface,
                    )
                    row.collapsedSummarySpans.isNotEmpty() -> TextSpansView(
                        spans = row.collapsedSummarySpans,
                        textStyle = MaterialTheme.typography.titleMedium,
                        mathFontSize = fontSize,
                        textColor = scheme.onSurface,
                        showDiffHighlights = false,
                    )
                }
            }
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
        if (row.isExpandable) {
            Box(
                contentAlignment = Alignment.Center,
                modifier = Modifier.size(36.dp),
            ) {
                Icon(
                    imageVector = RustMathIcons.ChevronDown,
                    contentDescription = strings.expandStepLabel,
                    tint = scheme.primary,
                    modifier = Modifier.size(20.dp),
                )
            }
        }
    }
}
