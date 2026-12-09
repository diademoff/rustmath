package org.rustmath.ui.screens.steps

import androidx.compose.animation.AnimatedContent
import androidx.compose.animation.Crossfade
import androidx.compose.animation.core.CubicBezierEasing
import androidx.compose.animation.core.tween
import androidx.compose.animation.fadeIn
import androidx.compose.animation.fadeOut
import androidx.compose.animation.slideInHorizontally
import androidx.compose.animation.slideOutHorizontally
import androidx.compose.animation.togetherWith
import androidx.compose.foundation.background
import androidx.compose.foundation.gestures.detectHorizontalDragGestures
import androidx.compose.foundation.horizontalScroll
import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.IntrinsicSize
import androidx.compose.foundation.layout.PaddingValues
import androidx.compose.foundation.layout.Row
import androidx.compose.foundation.layout.Spacer
import androidx.compose.foundation.layout.defaultMinSize
import androidx.compose.foundation.layout.fillMaxHeight
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.height
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.size
import androidx.compose.foundation.layout.width
import androidx.compose.foundation.rememberScrollState
import androidx.compose.foundation.shape.RoundedCornerShape
import androidx.compose.material3.ButtonDefaults
import androidx.compose.material3.FilledTonalButton
import androidx.compose.material3.FilledTonalIconButton
import androidx.compose.material3.Icon
import androidx.compose.material3.IconButton
import androidx.compose.material3.IconButtonDefaults
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableFloatStateOf
import androidx.compose.runtime.remember
import androidx.compose.runtime.setValue
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.draw.clip
import androidx.compose.ui.input.pointer.pointerInput
import androidx.compose.ui.text.font.FontWeight
import androidx.compose.ui.unit.dp
import androidx.compose.ui.unit.sp
import org.rustmath.model.StepCardDto
import org.rustmath.ui.i18n.UiStrings
import org.rustmath.ui.icons.RustMathIcons
import org.rustmath.ui.math.DisplayFormulaView
import org.rustmath.ui.math.TextSpansView

internal val M3EmphasizedEasing = CubicBezierEasing(0.2f, 0f, 0f, 1f)

/**
 * Expanded step body: cross-fading highlighted `before` equation, vertical downward arrow paired
 * with the explanation, M3 tonal "Why" and "Explain how" actions, highlighted `after` equation,
 * and an inline horizontal substep carousel when multiple substeps exist.
 */
@Composable
internal fun StepTransitionPane(
    row: VerticalStepRowModel,
    activeSlideIndex: Int,
    hasNextMainStep: Boolean,
    showCloseButton: Boolean,
    strings: UiStrings,
    onCollapse: () -> Unit,
    onSelectSlide: (Int) -> Unit,
    onAdvancePastLastSlide: () -> Unit,
    onOpenWhy: (StepCardDto) -> Unit,
    onOpenDrilldown: (StepDrilldownTarget) -> Unit,
    modifier: Modifier = Modifier,
) {
    val safeSlide = activeSlideIndex.coerceIn(0, row.slides.lastIndex.coerceAtLeast(0))
    val currentSlide = row.slides[safeSlide]
    val hasMultipleSlides = row.slides.size > 1
    var dragAccum by remember(row.index, safeSlide) { mutableFloatStateOf(0f) }

    Column(
        modifier = modifier
            .fillMaxWidth()
            .then(
                if (hasMultipleSlides) {
                    Modifier.pointerInput(row.index, safeSlide, row.slides.size) {
                        detectHorizontalDragGestures(
                            onDragStart = { dragAccum = 0f },
                            onHorizontalDrag = { _, dragAmount -> dragAccum += dragAmount },
                            onDragEnd = {
                                val threshold = 56f
                                when {
                                    dragAccum < -threshold && safeSlide < row.slides.lastIndex ->
                                        onSelectSlide(safeSlide + 1)
                                    dragAccum > threshold && safeSlide > 0 ->
                                        onSelectSlide(safeSlide - 1)
                                }
                                dragAccum = 0f
                            },
                        )
                    }
                } else {
                    Modifier
                },
            ),
    ) {
        TopHighlightedHeader(
            slide = currentSlide,
            isInitialProblem = row.isInitialProblem,
            showCloseButton = showCloseButton,
            strings = strings,
            onCollapse = onCollapse,
        )

        AnimatedContent(
            targetState = safeSlide,
            transitionSpec = {
                val forward = targetState >= initialState
                val enterOffset = { w: Int -> if (forward) w / 3 else -w / 3 }
                val exitOffset = { w: Int -> if (forward) -w / 3 else w / 3 }
                (slideInHorizontally(tween(220, easing = M3EmphasizedEasing), enterOffset) + fadeIn(tween(180)))
                    .togetherWith(
                        slideOutHorizontally(tween(200, easing = M3EmphasizedEasing), exitOffset) + fadeOut(tween(140)),
                    )
            },
            label = "substep_slide",
        ) { slideIdx ->
            val slide = row.slides[slideIdx.coerceIn(0, row.slides.lastIndex)]
            SlideTransitionBody(
                slide = slide,
                strings = strings,
                onOpenWhy = onOpenWhy,
                onOpenDrilldown = onOpenDrilldown,
            )
        }

        if (hasMultipleSlides) {
            SubstepCarouselBar(
                currentIndex = safeSlide,
                totalCount = row.slides.size,
                hasNextMainStep = hasNextMainStep,
                strings = strings,
                onPrev = { if (safeSlide > 0) onSelectSlide(safeSlide - 1) },
                onNext = {
                    if (safeSlide < row.slides.lastIndex) onSelectSlide(safeSlide + 1)
                    else onAdvancePastLastSlide()
                },
            )
        }
    }
}

@Composable
private fun TopHighlightedHeader(
    slide: StepSlide,
    isInitialProblem: Boolean,
    showCloseButton: Boolean,
    strings: UiStrings,
    onCollapse: () -> Unit,
) {
    val scheme = MaterialTheme.colorScheme
    val fontSize = if (isInitialProblem) 22.sp else 20.sp
    val weight = if (isInitialProblem) FontWeight.Bold else FontWeight.Normal

    Row(
        verticalAlignment = Alignment.Top,
        modifier = Modifier
            .fillMaxWidth()
            .padding(start = 16.dp, end = if (showCloseButton) 4.dp else 16.dp, top = 14.dp),
    ) {
        Box(
            modifier = Modifier
                .weight(1f)
                .padding(top = 4.dp)
                .horizontalScroll(rememberScrollState()),
        ) {
            Crossfade(
                targetState = Pair(slide.beforeDisplay, slide.beforeText),
                animationSpec = tween(200),
                label = "before_formula_crossfade",
            ) { (display, text) ->
                when {
                    display != null -> DisplayFormulaView(
                        node = display,
                        fontSize = fontSize,
                        textColor = scheme.onSurface,
                        fontWeight = weight,
                        showDiffHighlights = true,
                    )
                    text.isNotBlank() -> Text(text, fontSize = fontSize, fontWeight = weight, color = scheme.onSurface)
                    !slide.isConclusion && slide.summarySpans.isNotEmpty() -> TextSpansView(
                        spans = slide.summarySpans,
                        textStyle = MaterialTheme.typography.titleMedium,
                        mathFontSize = fontSize,
                        textColor = scheme.onSurface,
                    )
                }
            }
        }
        if (showCloseButton) {
            IconButton(onClick = onCollapse, modifier = Modifier.size(48.dp)) {
                Icon(
                    imageVector = RustMathIcons.Close,
                    contentDescription = strings.closeStepLabel,
                    tint = scheme.onSurfaceVariant,
                    modifier = Modifier.size(20.dp),
                )
            }
        }
    }
}

@Composable
private fun SlideTransitionBody(
    slide: StepSlide,
    strings: UiStrings,
    onOpenWhy: (StepCardDto) -> Unit,
    onOpenDrilldown: (StepDrilldownTarget) -> Unit,
) {
    val scheme = MaterialTheme.colorScheme
    Column(
        verticalArrangement = Arrangement.spacedBy(12.dp),
        modifier = Modifier
            .fillMaxWidth()
            .padding(start = 16.dp, end = 16.dp, top = 12.dp, bottom = 14.dp),
    ) {
        Row(
            modifier = Modifier
                .fillMaxWidth()
                .height(IntrinsicSize.Min),
            horizontalArrangement = Arrangement.spacedBy(12.dp),
        ) {
            StepDownArrow(
                modifier = Modifier
                    .padding(start = 6.dp, top = 2.dp, bottom = 2.dp)
                    .width(18.dp)
                    .fillMaxHeight(),
            )
            Column(
                verticalArrangement = Arrangement.spacedBy(10.dp),
                modifier = Modifier
                    .weight(1f)
                    .padding(vertical = 4.dp),
            ) {
                if (slide.descriptionSpans.isNotEmpty()) {
                    TextSpansView(slide.descriptionSpans, MaterialTheme.typography.bodyLarge, 16.sp, scheme.onSurface)
                } else if (slide.descriptionText.isNotBlank()) {
                    Text(slide.descriptionText, style = MaterialTheme.typography.bodyLarge, color = scheme.onSurface)
                }
                if (slide.confidence == "numeric") {
                    Text(
                        text = slide.confidenceLabel.ifBlank { strings.verifiedNumeric },
                        style = MaterialTheme.typography.labelMedium,
                        color = scheme.onSecondaryContainer,
                        modifier = Modifier
                            .clip(RoundedCornerShape(999.dp))
                            .background(scheme.secondaryContainer)
                            .padding(horizontal = 10.dp, vertical = 3.dp),
                    )
                }
                slide.inlineFigure?.let { InlineFigureBlock(it, strings) }
                slide.drilldown?.let { target ->
                    FilledTonalButton(
                        onClick = { onOpenDrilldown(target) },
                        shape = RoundedCornerShape(20.dp),
                        contentPadding = PaddingValues(horizontal = 16.dp, vertical = 10.dp),
                        colors = ButtonDefaults.filledTonalButtonColors(
                            containerColor = scheme.primaryContainer,
                            contentColor = scheme.onPrimaryContainer,
                        ),
                        modifier = Modifier.defaultMinSize(minHeight = 44.dp),
                    ) {
                        Text(strings.explainHow, style = MaterialTheme.typography.labelLarge, fontWeight = FontWeight.Medium)
                        Spacer(Modifier.width(6.dp))
                        Icon(RustMathIcons.ArrowForward, contentDescription = null, modifier = Modifier.size(16.dp))
                    }
                }
            }
            slide.whyStep?.let { whyTarget ->
                WhyTonalAction(strings.whyShortLabel, strings.whyButton) { onOpenWhy(whyTarget) }
            }
        }
        SlideResultFormula(slide = slide)
    }
}

@Composable
private fun WhyTonalAction(label: String, description: String, onClick: () -> Unit) {
    val scheme = MaterialTheme.colorScheme
    Column(horizontalAlignment = Alignment.CenterHorizontally, modifier = Modifier.padding(top = 2.dp)) {
        FilledTonalIconButton(
            onClick = onClick,
            colors = IconButtonDefaults.filledTonalIconButtonColors(
                containerColor = scheme.secondaryContainer,
                contentColor = scheme.onSecondaryContainer,
            ),
            modifier = Modifier.size(40.dp),
        ) {
            Icon(RustMathIcons.QuestionMark, contentDescription = description, modifier = Modifier.size(18.dp))
        }
        Spacer(Modifier.height(2.dp))
        Text(label, style = MaterialTheme.typography.labelMedium, color = scheme.onSurfaceVariant)
    }
}

@Composable
private fun SlideResultFormula(slide: StepSlide) {
    val scheme = MaterialTheme.colorScheme
    val sameDisplay = slide.beforeDisplay != null && slide.afterDisplay != null && slide.beforeDisplay == slide.afterDisplay
    val sameText = slide.beforeText.isNotBlank() && slide.beforeText == slide.afterText
    when {
        slide.isConclusion && slide.summarySpans.isNotEmpty() -> TextSpansView(
            spans = slide.summarySpans,
            textStyle = MaterialTheme.typography.titleMedium,
            mathFontSize = 20.sp,
            textColor = scheme.onSurface,
        )
        slide.afterDisplay != null && !sameDisplay -> Box(Modifier.horizontalScroll(rememberScrollState())) {
            DisplayFormulaView(slide.afterDisplay, 20.sp, scheme.onSurface, showDiffHighlights = true)
        }
        slide.afterText.isNotBlank() && !sameText -> Text(
            text = slide.afterText,
            style = MaterialTheme.typography.titleMedium,
            color = scheme.onSurface,
        )
    }
}
