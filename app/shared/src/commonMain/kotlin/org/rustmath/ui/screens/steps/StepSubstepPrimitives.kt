package org.rustmath.ui.screens.steps

import androidx.compose.foundation.Canvas
import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.FlowRow
import androidx.compose.foundation.layout.Row
import androidx.compose.foundation.layout.Spacer
import androidx.compose.foundation.layout.defaultMinSize
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.height
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.size
import androidx.compose.foundation.layout.width
import androidx.compose.foundation.rememberScrollState
import androidx.compose.material3.Icon
import androidx.compose.material3.IconButton
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.runtime.CompositionLocalProvider
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.geometry.CornerRadius
import androidx.compose.ui.geometry.Offset
import androidx.compose.ui.geometry.Size
import androidx.compose.ui.graphics.Path
import androidx.compose.ui.graphics.StrokeCap
import androidx.compose.ui.graphics.StrokeJoin
import androidx.compose.ui.graphics.drawscope.Stroke
import androidx.compose.ui.graphics.graphicsLayer
import androidx.compose.ui.platform.LocalLayoutDirection
import androidx.compose.ui.semantics.contentDescription
import androidx.compose.ui.semantics.semantics
import androidx.compose.ui.unit.LayoutDirection
import org.rustmath.model.CalcLineDto
import org.rustmath.model.DisplayNodeDto
import org.rustmath.model.DomainGuardItemDto
import org.rustmath.ui.MathLayout
import org.rustmath.ui.MathScroll
import org.rustmath.ui.components.StatusBadge
import org.rustmath.ui.i18n.UiStrings
import org.rustmath.ui.icons.RustMathIcons
import org.rustmath.ui.math.DisplayFormulaView
import org.rustmath.ui.math.DisplayText
import org.rustmath.ui.math.LocalMathFonts
import org.rustmath.ui.math.rememberMathFontSet
import org.rustmath.ui.motion.FluidMotion
import org.rustmath.ui.motion.lazyAnimateFloatAsState
import org.rustmath.ui.motion.pressBounce
import org.rustmath.ui.motion.rememberElasticPill
import org.rustmath.ui.motion.rememberFluidHaptics
import org.rustmath.ui.overflowScroll
import org.rustmath.ui.screens.NumberLineSignChartView
import org.rustmath.ui.screens.RootCheckView
import org.rustmath.ui.scrollableMath
import org.rustmath.ui.theme.FluidSize
import org.rustmath.ui.theme.FluidSpacing
import org.rustmath.ui.theme.MathTextSize
import org.rustmath.ui.theme.StepMetrics

/** Vertical connector arrow spanning the explanation height inside an expanded step. */
@Composable
internal fun StepDownArrow(modifier: Modifier = Modifier) {
    val arrowColor = MaterialTheme.colorScheme.outline
    Canvas(modifier = modifier.defaultMinSize(minHeight = StepMetrics.ConnectorHeight)) {
        val cx = size.width / 2f
        val topY = FluidSize.Stroke.toPx()
        val bottomY = (size.height - FluidSize.Stroke.toPx()).coerceAtLeast(topY + StepMetrics.ArrowStem.toPx())
        val headSize = StepMetrics.ArrowHead.toPx()
        val strokePx = FluidSize.Stroke.toPx()
        drawLine(
            color = arrowColor,
            start = Offset(cx, topY),
            end = Offset(cx, bottomY - FluidSize.Hairline.toPx()),
            strokeWidth = strokePx,
            cap = StrokeCap.Round,
        )
        val head = Path().apply {
            moveTo(cx - headSize, bottomY - headSize)
            lineTo(cx, bottomY)
            lineTo(cx + headSize, bottomY - headSize)
        }
        drawPath(
            path = head,
            color = arrowColor,
            style = Stroke(width = strokePx, cap = StrokeCap.Round, join = StrokeJoin.Round),
        )
    }
}

@Composable
internal fun InlineFigureBlock(
    figure: InlineStepFigure,
    strings: UiStrings,
) {
    when (figure) {
        is InlineStepFigure.Calculations -> CalculationLinesBlock(figure.lines)
        is InlineStepFigure.DomainGuards -> DomainGuardLinesBlock(figure.items, strings)
        is InlineStepFigure.RootChecks -> RootCheckView(figure.checks, strings)
        is InlineStepFigure.SignChart -> NumberLineSignChartView(figure.chart, strings)
    }
}

@Composable
internal fun CalculationLinesBlock(lines: List<CalcLineDto>) = MathLayout {
    val scheme = MaterialTheme.colorScheme
    val mathFonts = rememberMathFontSet()
    CompositionLocalProvider(LocalMathFonts provides mathFonts) {
        Column(verticalArrangement = Arrangement.spacedBy(FluidSpacing.Small), modifier = Modifier.fillMaxWidth()) {
            lines.forEach { line ->
                FlowRow(
                    itemVerticalAlignment = Alignment.CenterVertically,
                    horizontalArrangement = Arrangement.spacedBy(FluidSpacing.Small),
                    verticalArrangement = Arrangement.spacedBy(FluidSpacing.Tight),
                ) {
                    line.lhs?.let { CalculationTerm(it, equals = false, lhs = true) }
                    line.formula?.let { CalculationTerm(it, equals = line.lhs != null, formula = true) }
                    line.chain.forEachIndexed { idx, node ->
                        CalculationTerm(node, equals = idx > 0 || line.lhs != null || line.formula != null)
                    }
                    val indetDisplay = line.indeterminateDisplay
                    if (indetDisplay != null) {
                        Row(
                            verticalAlignment = Alignment.CenterVertically,
                            horizontalArrangement = Arrangement.spacedBy(FluidSpacing.Tight),
                            modifier = Modifier.overflowScroll(rememberScrollState()),
                        ) {
                            DisplayText("[", MathTextSize.Inline, scheme.onSurfaceVariant)
                            DisplayFormulaView(indetDisplay, MathTextSize.Inline, scheme.onSurfaceVariant, showDiffHighlights = false)
                            DisplayText("]", MathTextSize.Inline, scheme.onSurfaceVariant)
                        }
                    } else {
                        line.indeterminate?.let {
                            Text(it, style = MaterialTheme.typography.bodyMedium, color = scheme.onSurfaceVariant)
                        }
                    }
                    if (line.confidence == "numeric" && line.confidenceLabel.isNotBlank()) {
                        StatusBadge(line.confidenceLabel)
                    }
                }
            }
        }
    }
}

@Composable
private fun CalculationTerm(node: DisplayNodeDto, equals: Boolean, lhs: Boolean = false, formula: Boolean = false) {
    val scheme = MaterialTheme.colorScheme
    // Keep the equality sign with its right operand; only oversized terms need scrolling.
    Row(
        verticalAlignment = Alignment.CenterVertically,
        horizontalArrangement = Arrangement.spacedBy(FluidSpacing.Small),
        modifier = Modifier.scrollableMath(rememberScrollState()),
    ) {
        if (equals) DisplayText("=", MathTextSize.Inline, scheme.onSurfaceVariant)
        DisplayFormulaView(node, if (formula) MathTextSize.Explanation else MathTextSize.Inline, if (lhs) scheme.onSurfaceVariant else scheme.onSurface)
    }
}

@Composable
internal fun DomainGuardLinesBlock(items: List<DomainGuardItemDto>, strings: UiStrings) {
    val scheme = MaterialTheme.colorScheme
    Column(verticalArrangement = Arrangement.spacedBy(FluidSpacing.Small), modifier = Modifier.fillMaxWidth()) {
        Text(
            text = strings.domainRestrictionsLabel,
            style = MaterialTheme.typography.labelLarge,
            color = scheme.primary,
        )
        items.forEach { item ->
            MathScroll {
                DisplayFormulaView(item.constraint, MathTextSize.Explanation, scheme.onSurface)
            }
            item.simplified.forEach { node ->
                MathScroll {
                    DisplayFormulaView(node, MathTextSize.Inline, scheme.onSurfaceVariant)
                }
            }
        }
    }
}

/** Inline previous/next controls and elastic dual-spring pill indicator for substep slides. */
@Composable
internal fun SubstepCarouselBar(
    currentIndex: Int,
    totalCount: Int,
    hasNextMainStep: Boolean,
    strings: UiStrings,
    onPrev: () -> Unit,
    onNext: () -> Unit,
) {
    val scheme = MaterialTheme.colorScheme
    val haptics = rememberFluidHaptics()
    val isLastSlide = currentIndex >= totalCount - 1
    val nextRotation = lazyAnimateFloatAsState(
        targetValue = if (isLastSlide && hasNextMainStep) 90f else 0f,
        token = FluidMotion.Snappy,
    )

    Row(
        verticalAlignment = Alignment.CenterVertically,
        horizontalArrangement = Arrangement.SpaceBetween,
        modifier = Modifier
            .fillMaxWidth()
            .padding(horizontal = FluidSpacing.Small, vertical = FluidSpacing.Tight)
            .semantics { contentDescription = strings.substepOf(currentIndex + 1, totalCount) },
    ) {
        if (currentIndex > 0) {
            IconButton(
                onClick = { haptics.tick(); onPrev() },
                modifier = Modifier.size(FluidSize.TouchTarget).pressBounce(),
            ) {
                Icon(
                    imageVector = RustMathIcons.ChevronLeft,
                    contentDescription = strings.previousStep,
                    tint = scheme.onSurfaceVariant,
                    modifier = Modifier.size(FluidSize.Icon),
                )
            }
        } else {
            Spacer(Modifier.size(FluidSize.TouchTarget))
        }

        StepDotsIndicator(count = totalCount, selectedIndex = currentIndex)

        if (!isLastSlide || hasNextMainStep) {
            IconButton(
                onClick = { haptics.tick(); onNext() },
                modifier = Modifier.size(FluidSize.TouchTarget).pressBounce(),
            ) {
                Icon(
                    imageVector = RustMathIcons.ChevronRight,
                    contentDescription = strings.nextStepGuide,
                    tint = scheme.primary,
                    modifier = Modifier
                        .size(FluidSize.Icon)
                        .graphicsLayer { rotationZ = nextRotation.value },
                )
            }
        } else {
            Spacer(Modifier.size(FluidSize.TouchTarget))
        }
    }
}

/**
 * Static dots plus one elastic pill drawn in the draw phase: the leading edge springs ahead
 * (`PillLead`) while the trailing edge follows (`PillTrail`), with zero per-dot coroutines.
 */
@Composable
private fun StepDotsIndicator(
    count: Int,
    selectedIndex: Int,
) {
    val scheme = MaterialTheme.colorScheme
    val visibleCount = count.coerceIn(1, 9)
    val activeDot = if (count <= visibleCount) {
        selectedIndex.coerceIn(0, visibleCount - 1)
    } else {
        ((selectedIndex.toFloat() / (count - 1).coerceAtLeast(1)) * (visibleCount - 1)).toInt()
    }
    val dotIndex = if (LocalLayoutDirection.current == LayoutDirection.Rtl) visibleCount - activeDot - 1 else activeDot
    val pill = rememberElasticPill(dotIndex)
    val dotColor = scheme.outline
    val pillColor = scheme.primary
    val overhang = (StepMetrics.ActiveDot - StepMetrics.Dot) / 2
    val width = StepMetrics.Dot * visibleCount + FluidSpacing.Small * (visibleCount - 1) + overhang * 2

    Canvas(modifier = Modifier.width(width).height(StepMetrics.Dot)) {
        val dot = StepMetrics.Dot.toPx()
        val step = dot + FluidSpacing.Small.toPx()
        val firstCenter = overhang.toPx() + dot / 2f
        val cy = size.height / 2f
        repeat(visibleCount) { idx ->
            drawCircle(dotColor, radius = dot / 2f, center = Offset(firstCenter + idx * step, cy))
        }
        val halfPill = StepMetrics.ActiveDot.toPx() / 2f
        val left = firstCenter + pill.start * step - halfPill
        val right = firstCenter + pill.end * step + halfPill
        drawRoundRect(
            color = pillColor,
            topLeft = Offset(left, 0f),
            size = Size(right - left, size.height),
            cornerRadius = CornerRadius(size.height / 2f),
        )
    }
}
