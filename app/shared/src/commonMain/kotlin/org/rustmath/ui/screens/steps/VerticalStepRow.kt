package org.rustmath.ui.screens.steps

import androidx.compose.animation.Crossfade
import androidx.compose.animation.animateContentSize
import androidx.compose.animation.core.VisibilityThreshold
import androidx.compose.foundation.clickable
import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.Row
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.height
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.size
import androidx.compose.material3.Icon
import androidx.compose.material3.IconButton
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.runtime.State
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.draw.drawBehind
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.graphics.drawOutline
import androidx.compose.ui.graphics.drawscope.Stroke
import androidx.compose.ui.graphics.graphicsLayer
import androidx.compose.ui.graphics.lerp
import androidx.compose.ui.layout.layout
import androidx.compose.ui.semantics.Role
import androidx.compose.ui.semantics.semantics
import androidx.compose.ui.semantics.stateDescription
import androidx.compose.ui.text.font.FontWeight
import androidx.compose.ui.unit.Dp
import androidx.compose.ui.unit.IntSize
import androidx.compose.ui.unit.constrainHeight
import androidx.compose.ui.unit.constrainWidth
import androidx.compose.ui.unit.offset
import kotlin.math.roundToInt
import org.rustmath.model.StepCardDto
import org.rustmath.ui.MathScroll
import org.rustmath.ui.components.CloseIconButton
import org.rustmath.ui.i18n.UiStrings
import org.rustmath.ui.icons.RustMathIcons
import org.rustmath.ui.math.DisplayFormulaView
import org.rustmath.ui.math.TextSpansView
import org.rustmath.ui.motion.FluidMotion
import org.rustmath.ui.motion.LocalMotionScale
import org.rustmath.ui.motion.PRESS_SCALE_ROW
import org.rustmath.ui.motion.lazyAnimateFloatAsState
import org.rustmath.ui.motion.pressBounce
import org.rustmath.ui.motion.rememberFluidHaptics
import org.rustmath.ui.theme.FluidElevation
import org.rustmath.ui.theme.FluidEmphasis
import org.rustmath.ui.theme.FluidShapes
import org.rustmath.ui.theme.FluidSize
import org.rustmath.ui.theme.FluidSpacing
import org.rustmath.ui.theme.LocalSemanticColors
import org.rustmath.ui.theme.MathTextSize
import org.rustmath.ui.theme.guidedEmphasis

/**
 * One flat divider-separated row on the vertical derivation spine.
 *
 * Keeps a single stable top formula header mounted across collapsed and expanded states while
 * smoothly animating only the body below it via [animateContentSize]. Card chrome (inset,
 * corners, elevation, border, tint, dim scrim) is driven by two lazily animated progress values
 * read only in layout/draw phases, so mounted rows hold no idle animation coroutines and the
 * spring frames never recompose the row.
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
    onShowPlot: (() -> Unit)? = null,
) {
    val scheme = MaterialTheme.colorScheme
    val motionScale = LocalMotionScale.current
    val haptics = rememberFluidHaptics()
    val expand = lazyAnimateFloatAsState(if (isExpanded) 1f else 0f, FluidMotion.Morph)
    val restColor = scheme.background
    val cardColor = LocalSemanticColors.current.raisedSurface
    val outlineColor = scheme.outlineVariant
    val expandWithCue = { haptics.tick(); onExpand() }

    val safeSlide = activeSlideIndex.coerceIn(0, row.slides.lastIndex.coerceAtLeast(0))
    val currentSlide = row.slides[safeSlide]

    Box(
        modifier = modifier
            .fillMaxWidth()
            .progressInset({ expand.value }, horizontal = FluidSpacing.Small, vertical = FluidSpacing.Tight)
            .guidedEmphasis(isDimmed),
    ) {
        Column(
            modifier = Modifier
                .fillMaxWidth()
                .stepCardChrome(expand, restColor, cardColor, outlineColor)
                .semantics {
                    if (row.isExpandable) stateDescription = if (isExpanded) strings.expanded else strings.collapsed
                }
                .then(
                    if (!isExpanded && row.isExpandable) {
                        Modifier
                            .pressBounce(pressedScale = PRESS_SCALE_ROW)
                            .clickable(
                                role = Role.Button,
                                onClickLabel = strings.expandStepLabel,
                                onClick = expandWithCue,
                            )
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
                onShowPlot = onShowPlot,
                onCollapse = { haptics.release(); onCollapse() },
            )

            Box(
                modifier = Modifier
                    .fillMaxWidth()
                    .animateContentSize(FluidMotion.Morph.spec(motionScale, IntSize.VisibilityThreshold)),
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

            Box(
                modifier = Modifier
                    .padding(horizontal = FluidSpacing.Screen)
                    .fillMaxWidth()
                    .height(FluidSize.Hairline)
                    .drawBehind { drawRect(outlineColor.copy(alpha = (1f - expand.value.coerceIn(0f, 1f)) * 0.45f)) },
            )
        }
    }
}

/** Animated outer inset measured in the layout phase (no recomposition per frame). */
private fun Modifier.progressInset(progress: () -> Float, horizontal: Dp, vertical: Dp): Modifier =
    layout { measurable, constraints ->
        val p = progress().coerceIn(0f, 1f)
        val h = (horizontal.toPx() * p).roundToInt()
        val v = (vertical.toPx() * p).roundToInt()
        val placeable = measurable.measure(constraints.offset(-2 * h, -2 * v))
        layout(constraints.constrainWidth(placeable.width + 2 * h), constraints.constrainHeight(placeable.height + 2 * v)) {
            placeable.place(h, v)
        }
    }

/** Card corners, elevation, tint, and hairline border interpolated in layer/draw phases. */
private fun Modifier.stepCardChrome(
    expand: State<Float>,
    restColor: Color,
    cardColor: Color,
    outlineColor: Color,
): Modifier = graphicsLayer {
    val p = expand.value.coerceIn(0f, 1f)
    shape = FluidShapes.cardForProgress(p)
    clip = p > 0f
    shadowElevation = FluidElevation.Raised.toPx() * p
}.drawBehind {
    val p = expand.value.coerceIn(0f, 1f)
    drawRect(lerp(restColor, cardColor, p))
    if (p > 0.01f) {
        // A 2 dp centered stroke clipped by the layer leaves a crisp 1 dp inner border.
        val outline = FluidShapes.cardForProgress(p).createOutline(size, layoutDirection, this)
        drawOutline(outline, outlineColor.copy(alpha = FluidEmphasis.Border * p), style = Stroke(FluidSize.Stroke.toPx()))
    }
}

@Composable
private fun StepRowHeader(
    row: VerticalStepRowModel,
    slide: StepSlide,
    isExpanded: Boolean,
    showCloseButton: Boolean,
    strings: UiStrings,
    onShowPlot: (() -> Unit)?,
    onCollapse: () -> Unit,
) {
    val scheme = MaterialTheme.colorScheme
    val fontSize = if (row.isInitialProblem) MathTextSize.Preview else MathTextSize.Step
    val weight = if (row.isInitialProblem) FontWeight.Bold else FontWeight.Normal
    val display = if (isExpanded) slide.beforeDisplay else row.collapsedDisplay
    val text = if (isExpanded) slide.beforeText else row.collapsedText

    Row(
        verticalAlignment = Alignment.Top,
        horizontalArrangement = Arrangement.spacedBy(FluidSpacing.Small),
        modifier = Modifier
            .fillMaxWidth()
            .padding(start = FluidSpacing.Standard, end = FluidSpacing.Small, top = FluidSpacing.Standard),
    ) {
        Crossfade(
            targetState = Triple(display, text, isExpanded),
            modifier = Modifier.weight(1f).padding(top = FluidSpacing.Tight),
            animationSpec = FluidMotion.NavFade.float(LocalMotionScale.current),
            label = "step_header_formula",
        ) { (node, rawText, expanded) ->
            when {
                node != null -> MathScroll {
                    DisplayFormulaView(
                        node = node,
                        fontSize = fontSize,
                        textColor = scheme.onSurface,
                        fontWeight = weight,
                        showDiffHighlights = expanded,
                    )
                }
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
        if (isExpanded && onShowPlot != null) {
            IconButton(onClick = onShowPlot) {
                Icon(RustMathIcons.Graph, contentDescription = strings.jumpToGraph, tint = scheme.primary)
            }
        }
        when {
            isExpanded && showCloseButton -> CloseIconButton(strings.closeStepLabel, onCollapse)
            !isExpanded && row.isExpandable -> Box(
                contentAlignment = Alignment.Center,
                modifier = Modifier.size(FluidSize.TouchTarget),
            ) {
                Icon(
                    imageVector = RustMathIcons.ChevronDown,
                    contentDescription = null,
                    tint = scheme.primary,
                    modifier = Modifier.size(FluidSize.IconMedium),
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
            .padding(start = FluidSpacing.Standard, end = FluidSpacing.Large, top = FluidSpacing.Tight, bottom = FluidSpacing.Standard),
    ) {
        if (row.collapsedDescriptionSpans.isNotEmpty()) {
            TextSpansView(
                spans = row.collapsedDescriptionSpans,
                textStyle = MaterialTheme.typography.bodyLarge,
                mathFontSize = MathTextSize.Inline,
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
