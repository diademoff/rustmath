package org.rustmath.ui.screens.steps

import androidx.compose.animation.AnimatedContent
import androidx.compose.animation.SizeTransform
import androidx.compose.animation.core.CubicBezierEasing
import androidx.compose.animation.core.VisibilityThreshold
import androidx.compose.animation.fadeIn
import androidx.compose.animation.fadeOut
import androidx.compose.animation.slideInHorizontally
import androidx.compose.animation.slideOutHorizontally
import androidx.compose.animation.togetherWith
import androidx.compose.foundation.background
import androidx.compose.foundation.gestures.animateScrollBy
import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.PaddingValues
import androidx.compose.foundation.layout.Row
import androidx.compose.foundation.layout.RowScope
import androidx.compose.foundation.layout.Spacer
import androidx.compose.foundation.layout.defaultMinSize
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.height
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.size
import androidx.compose.foundation.layout.width
import androidx.compose.foundation.layout.wrapContentWidth
import androidx.compose.foundation.lazy.LazyListState
import androidx.compose.foundation.shape.RoundedCornerShape
import androidx.compose.material3.ButtonDefaults
import androidx.compose.material3.FilledTonalButton
import androidx.compose.material3.FilledTonalIconButton
import androidx.compose.material3.Icon
import androidx.compose.material3.IconButtonDefaults
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.runtime.withFrameNanos
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.draw.clip
import androidx.compose.ui.platform.LocalLayoutDirection
import androidx.compose.ui.text.font.FontWeight
import androidx.compose.ui.unit.IntOffset
import androidx.compose.ui.unit.IntSize
import androidx.compose.ui.unit.dp
import androidx.compose.ui.unit.sp
import kotlinx.coroutines.delay
import org.rustmath.ui.theme.LocalSemanticColors
import org.rustmath.model.StepCardDto
import org.rustmath.ui.i18n.UiStrings
import org.rustmath.ui.icons.RustMathIcons
import org.rustmath.ui.MathScroll
import org.rustmath.ui.math.DisplayFormulaView
import org.rustmath.ui.math.TextSpansView
import org.rustmath.ui.motion.FluidMotion
import org.rustmath.ui.motion.LocalMotionScale
import org.rustmath.ui.motion.pressBounce
import org.rustmath.ui.motion.rememberFluidHaptics
import org.rustmath.ui.theme.FluidShapes

internal val M3EmphasizedEasing = CubicBezierEasing(0.2f, 0f, 0f, 1f)

/**
 * Gently scrolls a [LazyListState] only when [targetIndex] is outside the comfortable viewport
 * band, avoiding jarring jumps on short lists or when the next step is already visible.
 */
internal suspend fun LazyListState.ensureItemComfortablyVisible(
    targetIndex: Int,
    bottomReservePx: Int,
    topMarginPx: Int,
) {
    withFrameNanos { }
    scrollVisibleIntoBand(targetIndex, bottomReservePx, topMarginPx)
    // Re-check once after the 240 ms card expand/collapse completes in case bottom grew under controls.
    delay(250L)
    scrollVisibleIntoBand(targetIndex, bottomReservePx, topMarginPx)
}

private suspend fun LazyListState.scrollVisibleIntoBand(
    targetIndex: Int,
    bottomReservePx: Int,
    topMarginPx: Int,
) {
    val info = layoutInfo
    val item = info.visibleItemsInfo.firstOrNull { it.index == targetIndex }
    if (item == null) {
        animateScrollToItem(index = targetIndex, scrollOffset = -topMarginPx)
        return
    }
    val viewportTop = info.viewportStartOffset + topMarginPx
    val viewportBottom = (info.viewportEndOffset - bottomReservePx).coerceAtLeast(viewportTop + 120)
    val delta = when {
        item.offset < viewportTop -> item.offset - viewportTop
        item.offset + item.size > viewportBottom -> minOf(
            item.offset + item.size - viewportBottom,
            item.offset - viewportTop,
        )
        else -> 0
    }
    if (delta != 0) {
        animateScrollBy(delta.toFloat(), FluidMotion.HeaderChrome.spec())
    }
}

/**
 * Expanded step body rendered beneath the stable step header: vertical downward arrow paired
 * with the explanation, M3 tonal "Why" and "Explain how" actions, highlighted `after` equation,
 * and an inline horizontal substep carousel when multiple substeps exist.
 */
@Composable
internal fun StepTransitionBodyPane(
    row: VerticalStepRowModel,
    activeSlideIndex: Int,
    hasNextMainStep: Boolean,
    strings: UiStrings,
    onSelectSlide: (Int) -> Unit,
    onAdvancePastLastSlide: () -> Unit,
    onOpenWhy: (StepCardDto) -> Unit,
    onOpenDrilldown: (StepDrilldownTarget) -> Unit,
    modifier: Modifier = Modifier,
) {
    val safeSlide = activeSlideIndex.coerceIn(0, row.slides.lastIndex.coerceAtLeast(0))
    val hasMultipleSlides = row.slides.size > 1
    val motionScale = LocalMotionScale.current
    val direction = LocalLayoutDirection.current
    val haptics = rememberFluidHaptics()

    Column(
        modifier = modifier
            .fillMaxWidth()
            .substepSwipe(row.index, safeSlide, row.slides.size, onSelectSlide),
    ) {
        AnimatedContent(
            targetState = safeSlide,
            transitionSpec = {
                val sign = direction.navigationSign(motionScale, forward = targetState >= initialState)
                val enterOffset = { w: Int -> sign * w / 3 }
                val exitOffset = { w: Int -> -sign * w / 3 }
                val slide = FluidMotion.NavSlide.spec(motionScale, IntOffset.VisibilityThreshold)
                val fade = FluidMotion.NavFade.float(motionScale)
                (slideInHorizontally(slide, enterOffset) + fadeIn(fade))
                    .togetherWith(slideOutHorizontally(slide, exitOffset) + fadeOut(fade))
                    .using(SizeTransform(clip = false) { _, _ -> FluidMotion.Morph.spec(motionScale, IntSize.VisibilityThreshold) })
            },
            label = "substep_slide",
        ) { slideIdx ->
            val slide = row.slides[slideIdx.coerceIn(0, row.slides.lastIndex)]
            SlideTransitionBody(
                slide = slide,
                strings = strings,
                onOpenWhy = onOpenWhy,
                onOpenDrilldown = { target -> haptics.confirm(); onOpenDrilldown(target) },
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
private fun TransitionRow(content: @Composable RowScope.() -> Unit) {
    // Let wrapped formulas determine the height; intrinsic estimates can omit the last line.
    Box(Modifier.fillMaxWidth().defaultMinSize(minHeight = 40.dp)) {
        Row(
            modifier = Modifier.fillMaxWidth().padding(start = 36.dp),
            horizontalArrangement = Arrangement.spacedBy(12.dp),
            content = content,
        )
        StepDownArrow(
            Modifier.matchParentSize()
                .wrapContentWidth(Alignment.Start)
                .padding(start = 6.dp, top = 2.dp, bottom = 2.dp)
                .width(18.dp),
        )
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
            .padding(start = 16.dp, end = 16.dp, top = 8.dp, bottom = 14.dp),
    ) {
        TransitionRow {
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
                    NumericConfidenceLabel(slide.confidenceLabel.ifBlank { strings.verifiedNumeric })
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
                        modifier = Modifier.defaultMinSize(minHeight = 48.dp).pressBounce(),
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
private fun NumericConfidenceLabel(label: String) {
    val palette = LocalSemanticColors.current.success
    Text(
        text = label,
        style = MaterialTheme.typography.labelMedium,
        color = palette.ink,
        modifier = Modifier
            .clip(FluidShapes.Pill)
            .background(palette.container)
            .padding(horizontal = 10.dp, vertical = 3.dp),
    )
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
            modifier = Modifier.size(40.dp).pressBounce(),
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
        slide.afterDisplay != null && !sameDisplay -> MathScroll {
            DisplayFormulaView(slide.afterDisplay, 20.sp, scheme.onSurface, showDiffHighlights = true)
        }
        slide.afterText.isNotBlank() && !sameText -> Text(
            text = slide.afterText,
            style = MaterialTheme.typography.titleMedium,
            color = scheme.onSurface,
        )
    }
}
