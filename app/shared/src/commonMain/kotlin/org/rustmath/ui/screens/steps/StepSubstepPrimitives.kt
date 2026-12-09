package org.rustmath.ui.screens.steps

import androidx.compose.animation.core.animateDpAsState
import androidx.compose.animation.core.animateFloatAsState
import androidx.compose.animation.core.tween
import androidx.compose.foundation.Canvas
import androidx.compose.foundation.background
import androidx.compose.foundation.horizontalScroll
import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.Row
import androidx.compose.foundation.layout.Spacer
import androidx.compose.foundation.layout.defaultMinSize
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.height
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.size
import androidx.compose.foundation.layout.width
import androidx.compose.foundation.rememberScrollState
import androidx.compose.foundation.shape.CircleShape
import androidx.compose.material3.Icon
import androidx.compose.material3.IconButton
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.runtime.CompositionLocalProvider
import androidx.compose.runtime.getValue
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.draw.clip
import androidx.compose.ui.draw.rotate
import androidx.compose.ui.geometry.Offset
import androidx.compose.ui.graphics.Path
import androidx.compose.ui.graphics.StrokeCap
import androidx.compose.ui.graphics.StrokeJoin
import androidx.compose.ui.graphics.drawscope.Stroke
import androidx.compose.ui.semantics.contentDescription
import androidx.compose.ui.semantics.semantics
import androidx.compose.ui.unit.dp
import androidx.compose.ui.unit.sp
import org.rustmath.model.CalcLineDto
import org.rustmath.model.DomainGuardItemDto
import org.rustmath.ui.i18n.UiStrings
import org.rustmath.ui.icons.RustMathIcons
import org.rustmath.ui.math.DisplayFormulaView
import org.rustmath.ui.math.DisplayText
import org.rustmath.ui.math.LocalMathFonts
import org.rustmath.ui.math.rememberMathFontSet
import org.rustmath.ui.screens.NumberLineSignChartView
import org.rustmath.ui.screens.RootCheckView

/** Vertical connector arrow spanning the explanation height inside an expanded step. */
@Composable
internal fun StepDownArrow(modifier: Modifier = Modifier) {
    val arrowColor = MaterialTheme.colorScheme.outline.copy(alpha = 0.7f)
    Canvas(modifier = modifier.defaultMinSize(minHeight = 36.dp)) {
        val cx = size.width / 2f
        val topY = 2.dp.toPx()
        val bottomY = (size.height - 2.dp.toPx()).coerceAtLeast(topY + 12.dp.toPx())
        val headSize = 5.5.dp.toPx()
        val strokePx = 1.8.dp.toPx()
        drawLine(
            color = arrowColor,
            start = Offset(cx, topY),
            end = Offset(cx, bottomY - 1.dp.toPx()),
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
internal fun CalculationLinesBlock(lines: List<CalcLineDto>) {
    val scheme = MaterialTheme.colorScheme
    val mathFonts = rememberMathFontSet()
    CompositionLocalProvider(LocalMathFonts provides mathFonts) {
        Column(verticalArrangement = Arrangement.spacedBy(6.dp), modifier = Modifier.fillMaxWidth()) {
            lines.forEach { line ->
                Row(
                    verticalAlignment = Alignment.CenterVertically,
                    horizontalArrangement = Arrangement.spacedBy(6.dp),
                    modifier = Modifier.horizontalScroll(rememberScrollState()),
                ) {
                    line.lhs?.let {
                        DisplayFormulaView(it, 16.sp, scheme.onSurfaceVariant)
                        if (line.formula != null || line.chain.isNotEmpty()) {
                            DisplayText("=", 16.sp, scheme.onSurfaceVariant)
                        }
                    }
                    line.formula?.let { DisplayFormulaView(it, 17.sp, scheme.onSurface) }
                    line.chain.forEachIndexed { idx, node ->
                        if (idx > 0 || line.formula != null) {
                            DisplayText("=", 16.sp, scheme.onSurfaceVariant)
                        }
                        DisplayFormulaView(node, 16.sp, scheme.onSurface)
                    }
                    val indetDisplay = line.indeterminateDisplay
                    if (indetDisplay != null) {
                        Row(
                            verticalAlignment = Alignment.CenterVertically,
                            horizontalArrangement = Arrangement.spacedBy(2.dp),
                            modifier = Modifier.padding(start = 6.dp),
                        ) {
                            DisplayText("[", 16.sp, scheme.onSurfaceVariant)
                            DisplayFormulaView(indetDisplay, 15.sp, scheme.onSurfaceVariant, showDiffHighlights = false)
                            DisplayText("]", 16.sp, scheme.onSurfaceVariant)
                        }
                    } else {
                        line.indeterminate?.let {
                            Text(it, style = MaterialTheme.typography.bodyMedium, color = scheme.onSurfaceVariant)
                        }
                    }
                    if (line.confidence == "numeric" && line.confidenceLabel.isNotBlank()) {
                        Text(line.confidenceLabel, style = MaterialTheme.typography.labelSmall, color = scheme.primary)
                    }
                }
            }
        }
    }
}

@Composable
internal fun DomainGuardLinesBlock(items: List<DomainGuardItemDto>, strings: UiStrings) {
    val scheme = MaterialTheme.colorScheme
    Column(verticalArrangement = Arrangement.spacedBy(6.dp), modifier = Modifier.fillMaxWidth()) {
        Text(
            text = strings.domainRestrictionsLabel,
            style = MaterialTheme.typography.labelLarge,
            color = scheme.primary,
        )
        items.forEach { item ->
            Box(Modifier.horizontalScroll(rememberScrollState())) {
                DisplayFormulaView(item.constraint, 17.sp, scheme.onSurface)
            }
            item.simplified.forEach { node ->
                Box(Modifier.horizontalScroll(rememberScrollState())) {
                    DisplayFormulaView(node, 15.sp, scheme.onSurfaceVariant)
                }
            }
        }
    }
}

/** Inline previous/next controls and animated Material 3 dot indicator for substep slides. */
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
    val isLastSlide = currentIndex >= totalCount - 1
    val nextRotation by animateFloatAsState(
        targetValue = if (isLastSlide && hasNextMainStep) 90f else 0f,
        animationSpec = tween(200, easing = M3EmphasizedEasing),
        label = "substep_next_rotation",
    )

    Row(
        verticalAlignment = Alignment.CenterVertically,
        horizontalArrangement = Arrangement.SpaceBetween,
        modifier = Modifier
            .fillMaxWidth()
            .padding(horizontal = 8.dp, vertical = 4.dp)
            .semantics { contentDescription = strings.substepOf(currentIndex + 1, totalCount) },
    ) {
        if (currentIndex > 0) {
            IconButton(onClick = onPrev, modifier = Modifier.size(48.dp)) {
                Icon(
                    imageVector = RustMathIcons.ChevronLeft,
                    contentDescription = strings.previousStep,
                    tint = scheme.onSurfaceVariant,
                    modifier = Modifier.size(22.dp),
                )
            }
        } else {
            Spacer(Modifier.size(48.dp))
        }

        StepDotsIndicator(count = totalCount, selectedIndex = currentIndex)

        if (!isLastSlide || hasNextMainStep) {
            IconButton(onClick = onNext, modifier = Modifier.size(48.dp)) {
                Icon(
                    imageVector = RustMathIcons.ChevronRight,
                    contentDescription = strings.nextStepGuide,
                    tint = scheme.primary,
                    modifier = Modifier
                        .size(22.dp)
                        .rotate(nextRotation),
                )
            }
        } else {
            Spacer(Modifier.size(48.dp))
        }
    }
}

@Composable
private fun StepDotsIndicator(
    count: Int,
    selectedIndex: Int,
) {
    val scheme = MaterialTheme.colorScheme
    val visibleCount = count.coerceAtMost(9)
    val activeDot = if (count <= visibleCount) {
        selectedIndex.coerceIn(0, visibleCount - 1)
    } else {
        ((selectedIndex.toFloat() / (count - 1).coerceAtLeast(1)) * (visibleCount - 1)).toInt()
    }
    Row(
        horizontalArrangement = Arrangement.spacedBy(6.dp),
        verticalAlignment = Alignment.CenterVertically,
    ) {
        repeat(visibleCount) { idx ->
            val selected = idx == activeDot
            val dotWidth by animateDpAsState(
                targetValue = if (selected) 18.dp else 6.dp,
                animationSpec = tween(200, easing = M3EmphasizedEasing),
                label = "dot_width_$idx",
            )
            Box(
                modifier = Modifier
                    .height(6.dp)
                    .width(dotWidth)
                    .clip(CircleShape)
                    .background(if (selected) scheme.primary else scheme.outlineVariant),
            )
        }
    }
}
