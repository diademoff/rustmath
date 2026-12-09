package org.rustmath.ui.screens

import androidx.compose.foundation.BorderStroke
import androidx.compose.foundation.horizontalScroll
import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.Row
import androidx.compose.foundation.layout.Spacer
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.height
import androidx.compose.foundation.layout.navigationBarsPadding
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.width
import androidx.compose.foundation.rememberScrollState
import androidx.compose.foundation.shape.RoundedCornerShape
import androidx.compose.foundation.verticalScroll
import androidx.compose.material3.ExperimentalMaterial3Api
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.ModalBottomSheet
import androidx.compose.material3.Surface
import androidx.compose.material3.Text
import androidx.compose.material3.rememberModalBottomSheetState
import androidx.compose.runtime.Composable
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.text.font.FontWeight
import androidx.compose.ui.unit.dp
import androidx.compose.ui.unit.sp
import org.rustmath.model.StepCardDto
import org.rustmath.model.TextSpanDto
import org.rustmath.model.TheoryCardDto
import org.rustmath.ui.i18n.UiStrings
import org.rustmath.ui.math.DisplayFormulaView
import org.rustmath.ui.math.TextSpansView
import org.rustmath.ui.screens.steps.StepDownArrow

@OptIn(ExperimentalMaterial3Api::class)
@Composable
fun WhySheet(
    step: StepCardDto,
    theoryCards: Map<String, TheoryCardDto> = emptyMap(),
    strings: UiStrings,
    onDismiss: () -> Unit,
) {
    if (!hasSubstantiveWhy(step, theoryCards)) return
    val sheetState = rememberModalBottomSheetState(skipPartiallyExpanded = true)
    ModalBottomSheet(
        onDismissRequest = onDismiss,
        sheetState = sheetState,
    ) {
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
        verticalArrangement = Arrangement.spacedBy(14.dp),
        modifier = modifier.padding(horizontal = 20.dp, vertical = 8.dp),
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
        VerificationFooter(step = step, strings = strings)
        Spacer(Modifier.height(20.dp))
    }
}

@Composable
private fun CurrentStepContextCard(step: StepCardDto, strings: UiStrings) {
    val scheme = MaterialTheme.colorScheme
    Surface(
        shape = RoundedCornerShape(14.dp),
        color = scheme.surfaceContainer,
        border = BorderStroke(1.dp, scheme.outlineVariant.copy(alpha = 0.45f)),
        modifier = Modifier.fillMaxWidth(),
    ) {
        Column(
            verticalArrangement = Arrangement.spacedBy(8.dp),
            modifier = Modifier.padding(14.dp),
        ) {
            Text(
                text = strings.whyCurrentStep,
                style = MaterialTheme.typography.labelMedium,
                color = scheme.primary,
            )
            if (step.titleSpans.isNotEmpty()) {
                TextSpansView(
                    spans = step.titleSpans,
                    textStyle = MaterialTheme.typography.bodyMedium,
                    mathFontSize = 16.sp,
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
                textStyle = MaterialTheme.typography.bodyLarge,
                mathFontSize = 18.sp,
                color = scheme.primary,
            )
        }
        before != null && after != null && before != after -> {
            Box(Modifier.horizontalScroll(rememberScrollState())) {
                DisplayFormulaView(before, 17.sp, scheme.onSurfaceVariant, showDiffHighlights = false)
            }
            StepDownArrow(modifier = Modifier.height(26.dp).width(24.dp))
            Box(Modifier.horizontalScroll(rememberScrollState())) {
                DisplayFormulaView(after, 18.sp, scheme.primary, showDiffHighlights = false)
            }
        }
        after != null -> {
            Box(Modifier.horizontalScroll(rememberScrollState())) {
                DisplayFormulaView(after, 18.sp, scheme.primary, showDiffHighlights = false)
            }
        }
        step.before.isNotBlank() && step.after.isNotBlank() && step.before != step.after -> {
            RewriteTransition(
                before = step.before,
                after = step.after,
                beforeFontSize = 17.sp,
                afterFontSize = 18.sp,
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
            mathFontSize = 17.sp,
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
    Surface(
        shape = RoundedCornerShape(14.dp),
        color = scheme.surfaceContainer,
        border = BorderStroke(1.dp, scheme.outlineVariant.copy(alpha = 0.45f)),
        modifier = Modifier.fillMaxWidth(),
    ) {
        Column(
            verticalArrangement = Arrangement.spacedBy(8.dp),
            modifier = Modifier.padding(14.dp),
        ) {
            Text(
                text = strings.whyFormula,
                style = MaterialTheme.typography.labelMedium,
                color = scheme.primary,
            )
            if (theory.formulaSpans.isNotEmpty()) {
                SingleOrFlowSpans(
                    spans = theory.formulaSpans,
                    textStyle = MaterialTheme.typography.bodyLarge,
                    mathFontSize = 18.sp,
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

    Surface(
        shape = RoundedCornerShape(14.dp),
        color = scheme.surfaceContainer,
        border = BorderStroke(1.dp, scheme.outlineVariant.copy(alpha = 0.45f)),
        modifier = Modifier.fillMaxWidth(),
    ) {
        Column(
            verticalArrangement = Arrangement.spacedBy(8.dp),
            modifier = Modifier.padding(14.dp),
        ) {
            Text(
                text = strings.whyExample,
                style = MaterialTheme.typography.labelMedium,
                color = scheme.primary,
            )
            if (showTransition) {
                Box(Modifier.horizontalScroll(rememberScrollState())) {
                    DisplayFormulaView(before, 19.sp, scheme.onSurfaceVariant, showDiffHighlights = false)
                }
                StepDownArrow(modifier = Modifier.height(26.dp).width(24.dp))
            }
            when {
                afterSpans.isNotEmpty() -> SingleOrFlowSpans(
                    spans = afterSpans,
                    textStyle = MaterialTheme.typography.bodyLarge,
                    mathFontSize = 19.sp,
                    color = scheme.primary,
                )
                after != null -> Box(Modifier.horizontalScroll(rememberScrollState())) {
                    DisplayFormulaView(after, 19.sp, scheme.primary, showDiffHighlights = false)
                }
                theory.exampleBefore.isNotBlank() &&
                    theory.exampleAfter.isNotBlank() &&
                    theory.exampleBefore != theory.exampleAfter -> RewriteTransition(
                    before = theory.exampleBefore,
                    after = theory.exampleAfter,
                    beforeFontSize = 19.sp,
                    afterFontSize = 19.sp,
                    afterColor = scheme.primary,
                )
            }
        }
    }
}

@Composable
private fun SingleOrFlowSpans(
    spans: List<TextSpanDto>,
    textStyle: androidx.compose.ui.text.TextStyle,
    mathFontSize: androidx.compose.ui.unit.TextUnit,
    color: androidx.compose.ui.graphics.Color,
) {
    val singleMath = spans.singleOrNull() as? TextSpanDto.Math
    if (singleMath != null) {
        Box(Modifier.horizontalScroll(rememberScrollState())) {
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
            textStyle = textStyle,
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

@Composable
private fun VerificationFooter(step: StepCardDto, strings: UiStrings) {
    if (!step.verified) return
    Row(
        verticalAlignment = Alignment.CenterVertically,
        horizontalArrangement = Arrangement.SpaceBetween,
        modifier = Modifier.fillMaxWidth(),
    ) {
        Text(
            text = whyVerificationText(step, strings),
            style = MaterialTheme.typography.labelMedium,
            color = MaterialTheme.colorScheme.primary,
        )
    }
}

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
