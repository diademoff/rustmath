package org.rustmath.ui.screens

import androidx.compose.foundation.BorderStroke
import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.Spacer
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.height
import androidx.compose.foundation.layout.navigationBarsPadding
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.width
import androidx.compose.foundation.rememberScrollState
import androidx.compose.foundation.verticalScroll
import androidx.compose.material3.ExperimentalMaterial3Api
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.SheetState
import androidx.compose.material3.Surface
import androidx.compose.material3.Text
import androidx.compose.material3.rememberModalBottomSheetState
import androidx.compose.runtime.Composable
import androidx.compose.ui.Modifier
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.text.font.FontWeight
import androidx.compose.ui.unit.TextUnit
import org.rustmath.model.StepCardDto
import org.rustmath.model.TextSpanDto
import org.rustmath.model.TheoryCardDto
import org.rustmath.ui.MathScroll
import org.rustmath.ui.glass.FluidModalBottomSheet
import org.rustmath.ui.i18n.UiStrings
import org.rustmath.ui.math.DisplayFormulaView
import org.rustmath.ui.math.TextSpansView
import org.rustmath.ui.screens.steps.StepDownArrow
import org.rustmath.ui.theme.FluidEmphasis
import org.rustmath.ui.theme.FluidShapes
import org.rustmath.ui.theme.FluidSize
import org.rustmath.ui.theme.FluidSpacing
import org.rustmath.ui.theme.MathTextSize
import org.rustmath.ui.theme.StepMetrics

@OptIn(ExperimentalMaterial3Api::class)
@Composable
fun WhySheet(
    step: StepCardDto,
    theoryCards: Map<String, TheoryCardDto> = emptyMap(),
    strings: UiStrings,
    onDismiss: () -> Unit,
    sheetState: SheetState = rememberModalBottomSheetState(skipPartiallyExpanded = true),
) {
    if (!hasSubstantiveWhy(step, theoryCards)) return
    FluidModalBottomSheet(onDismissRequest = onDismiss, sheetState = sheetState) {
        WhySheetContent(
            step = step,
            theoryCards = theoryCards,
            strings = strings,
            modifier = Modifier
                .fillMaxWidth()
                .verticalScroll(rememberScrollState())
                .navigationBarsPadding(),
        )
    }
}

@Composable
internal fun WhySheetContent(
    step: StepCardDto,
    theoryCards: Map<String, TheoryCardDto>,
    strings: UiStrings,
    modifier: Modifier = Modifier,
) {
    val scheme = MaterialTheme.colorScheme
    Column(
        verticalArrangement = Arrangement.spacedBy(FluidSpacing.Standard),
        modifier = modifier.padding(horizontal = FluidSpacing.Screen, vertical = FluidSpacing.Small),
    ) {
        Text(
            text = strings.whyTitle,
            style = MaterialTheme.typography.titleLarge,
            fontWeight = FontWeight.SemiBold,
            color = scheme.onSurface,
        )
        CurrentStepContextCard(step = step, strings = strings)
        val theory = resolveTheory(step, theoryCards)
        if (theory != null) {
            TheoryExplanation(theory = theory)
            TheoryFormulaCard(theory = theory, strings = strings)
            if (hasRenderableExample(theory)) {
                TheoryExampleCard(theory = theory, strings = strings)
            }
        }
        Spacer(Modifier.height(FluidSpacing.Large))
    }
}

@Composable
private fun WhyCard(title: String, content: @Composable () -> Unit) {
    val scheme = MaterialTheme.colorScheme
    Surface(
        shape = FluidShapes.CardCompact,
        color = scheme.surfaceContainer,
        border = BorderStroke(FluidSize.Hairline, scheme.outlineVariant.copy(alpha = FluidEmphasis.Border)),
        modifier = Modifier.fillMaxWidth(),
    ) {
        Column(
            verticalArrangement = Arrangement.spacedBy(FluidSpacing.Small),
            modifier = Modifier.padding(FluidSpacing.Card),
        ) {
            Text(
                text = title,
                style = MaterialTheme.typography.labelMedium,
                color = scheme.primary,
            )
            content()
        }
    }
}

@Composable
private fun CurrentStepContextCard(step: StepCardDto, strings: UiStrings) {
    val scheme = MaterialTheme.colorScheme
    WhyCard(strings.whyCurrentStep) {
        if (step.titleSpans.isNotEmpty()) {
            TextSpansView(
                spans = step.titleSpans,
                textStyle = MaterialTheme.typography.bodyMedium,
                mathFontSize = MathTextSize.Inline,
                textColor = scheme.onSurface,
            )
        } else if (step.text.isNotBlank()) {
            Text(
                text = step.text,
                style = MaterialTheme.typography.bodyMedium,
                color = scheme.onSurface,
            )
        }
        CurrentStepMathBody(step = step)
    }
}

@Composable
private fun CurrentStepMathBody(step: StepCardDto) {
    val scheme = MaterialTheme.colorScheme
    val before = step.beforeDisplay
    val after = step.afterDisplay
    when {
        step.kind == "conclusion" && step.summarySpans.isNotEmpty() -> {
            SingleOrFlowSpans(
                spans = step.summarySpans,
                mathFontSize = MathTextSize.Explanation,
                color = scheme.primary,
            )
        }
        before != null && after != null && before != after -> {
            MathScroll {
                DisplayFormulaView(before, MathTextSize.Explanation, scheme.onSurfaceVariant, showDiffHighlights = false)
            }
            StepDownArrow(modifier = Modifier.height(FluidSize.Icon).width(StepMetrics.ConnectorWidth))
            MathScroll {
                DisplayFormulaView(after, MathTextSize.Explanation, scheme.primary, showDiffHighlights = false)
            }
        }
        after != null -> {
            MathScroll {
                DisplayFormulaView(after, MathTextSize.Explanation, scheme.primary, showDiffHighlights = false)
            }
        }
        step.before.isNotBlank() && step.after.isNotBlank() && step.before != step.after -> {
            RewriteTransition(
                before = step.before,
                after = step.after,
                beforeFontSize = MathTextSize.Explanation,
                afterFontSize = MathTextSize.Explanation,
                afterColor = scheme.primary,
            )
        }
    }
}

@Composable
private fun TheoryExplanation(theory: TheoryCardDto) {
    val scheme = MaterialTheme.colorScheme
    if (theory.explanationSpans.isNotEmpty()) {
        TextSpansView(
            spans = theory.explanationSpans,
            textStyle = MaterialTheme.typography.bodyLarge,
            mathFontSize = MathTextSize.Explanation,
            textColor = scheme.onSurface,
        )
    } else if (theory.explanation.isNotBlank()) {
        Text(
            text = theory.explanation,
            style = MaterialTheme.typography.bodyLarge,
            color = scheme.onSurface,
        )
    }
}

@Composable
private fun TheoryFormulaCard(theory: TheoryCardDto, strings: UiStrings) {
    if (theory.formulaSpans.isEmpty() && theory.formula.isBlank()) return
    val scheme = MaterialTheme.colorScheme
    WhyCard(strings.whyFormula) {
        if (theory.formulaSpans.isNotEmpty()) {
            SingleOrFlowSpans(
                spans = theory.formulaSpans,
                mathFontSize = MathTextSize.Explanation,
                color = scheme.onSurface,
            )
        } else {
            Text(
                text = theory.formula,
                style = MaterialTheme.typography.bodyMedium,
                color = scheme.onSurfaceVariant,
            )
        }
    }
}

@Composable
private fun TheoryExampleCard(theory: TheoryCardDto, strings: UiStrings) {
    val scheme = MaterialTheme.colorScheme
    val before = theory.exampleBeforeDisplay
    val after = theory.exampleAfterDisplay
    val afterSpans = theory.exampleAfterSpans
    val singleAfterNode = (afterSpans.singleOrNull() as? TextSpanDto.Math)?.display ?: after
    val showTransition = before != null && (afterSpans.isNotEmpty() || (after != null && before != after)) &&
        !(afterSpans.size == 1 && singleAfterNode == before)

    WhyCard(strings.whyExample) {
        if (showTransition) {
            MathScroll {
                DisplayFormulaView(before, MathTextSize.Explanation, scheme.onSurfaceVariant, showDiffHighlights = false)
            }
            StepDownArrow(modifier = Modifier.height(FluidSize.Icon).width(StepMetrics.ConnectorWidth))
        }
        when {
            afterSpans.isNotEmpty() -> SingleOrFlowSpans(
                spans = afterSpans,
                mathFontSize = MathTextSize.Explanation,
                color = scheme.primary,
            )
            after != null -> MathScroll {
                DisplayFormulaView(after, MathTextSize.Explanation, scheme.primary, showDiffHighlights = false)
            }
            theory.exampleBefore.isNotBlank() &&
                theory.exampleAfter.isNotBlank() &&
                theory.exampleBefore != theory.exampleAfter -> RewriteTransition(
                before = theory.exampleBefore,
                after = theory.exampleAfter,
                beforeFontSize = MathTextSize.Explanation,
                afterFontSize = MathTextSize.Explanation,
                afterColor = scheme.primary,
            )
        }
    }
}

@Composable
private fun SingleOrFlowSpans(
    spans: List<TextSpanDto>,
    mathFontSize: androidx.compose.ui.unit.TextUnit,
    color: androidx.compose.ui.graphics.Color,
) {
    val singleMath = spans.singleOrNull() as? TextSpanDto.Math
    if (singleMath != null) {
        MathScroll {
            DisplayFormulaView(
                node = singleMath.display,
                fontSize = mathFontSize,
                textColor = color,
                showDiffHighlights = false,
            )
        }
    } else {
        TextSpansView(
            spans = spans,
            textStyle = MaterialTheme.typography.bodyLarge,
            mathFontSize = mathFontSize,
            textColor = color,
            showDiffHighlights = false,
        )
    }
}

private fun hasRenderableExample(theory: TheoryCardDto): Boolean =
    theory.exampleAfterSpans.isNotEmpty() ||
        theory.exampleAfterDisplay != null ||
        (theory.exampleBefore.isNotBlank() &&
            theory.exampleAfter.isNotBlank() &&
            theory.exampleBefore != theory.exampleAfter)

internal fun resolveTheory(step: StepCardDto, theoryCards: Map<String, TheoryCardDto>): TheoryCardDto? =
    step.whyId?.let { theoryCards[it] } ?: step.why

internal fun TheoryCardDto.hasSubstantiveExplanation(): Boolean =
    explanationSpans.any { span ->
        when (span) {
            is TextSpanDto.Text -> span.text.isNotBlank()
            is TextSpanDto.Math -> true
        }
    } || explanation.isNotBlank()

internal fun hasSubstantiveWhy(step: StepCardDto, theoryCards: Map<String, TheoryCardDto>): Boolean =
    resolveTheory(step, theoryCards)?.hasSubstantiveExplanation() == true

internal fun whyVerificationText(step: StepCardDto, strings: UiStrings): String =
    step.confidenceLabel.ifBlank {
        if (step.confidence == "numeric") strings.verifiedNumeric else strings.verifiedProved
    }

/** Legacy textual transition used when a step has no structured display tree. */
@Composable
private fun RewriteTransition(
    before: String,
    after: String,
    beforeFontSize: TextUnit,
    afterFontSize: TextUnit,
    afterColor: Color,
) {
    Text(before, fontSize = beforeFontSize, color = MaterialTheme.colorScheme.onSurfaceVariant)
    StepDownArrow(modifier = Modifier.height(FluidSize.Icon).width(FluidSize.Icon))
    Text(after, fontSize = afterFontSize, color = afterColor)
}
