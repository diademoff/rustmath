package org.rustmath.ui.screens

import androidx.compose.foundation.horizontalScroll
import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.Row
import androidx.compose.foundation.layout.Spacer
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.height
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.rememberScrollState
import androidx.compose.material3.ExperimentalMaterial3Api
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.ModalBottomSheet
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.text.font.FontWeight
import androidx.compose.ui.unit.dp
import androidx.compose.ui.unit.sp
import org.rustmath.model.StepCardDto
import org.rustmath.model.TheoryCardDto
import org.rustmath.ui.i18n.UiStrings
import org.rustmath.ui.math.DisplayFormulaView
import org.rustmath.ui.math.TextSpansView

@OptIn(ExperimentalMaterial3Api::class)
@Composable
fun WhySheet(
    step: StepCardDto,
    theoryCards: Map<String, TheoryCardDto> = emptyMap(),
    strings: UiStrings,
    onDismiss: () -> Unit,
) {
    ModalBottomSheet(onDismissRequest = onDismiss) {
        Column(
            verticalArrangement = Arrangement.spacedBy(12.dp),
            modifier = Modifier
                .fillMaxWidth()
                .padding(horizontal = 20.dp, vertical = 8.dp),
        ) {
            Text(text = strings.whyTitle, style = MaterialTheme.typography.titleLarge)
            val theory = resolveTheory(step, theoryCards)
            if (theory != null) {
                Text(
                    text = theory.explanation,
                    style = MaterialTheme.typography.bodyLarge,
                    color = MaterialTheme.colorScheme.onSurface,
                )
                TheoryFormula(theory = theory, strings = strings)
                Text(
                    text = strings.whyExample,
                    style = MaterialTheme.typography.labelLarge,
                    color = MaterialTheme.colorScheme.primary,
                )
                TheoryExample(theory = theory)
            } else {
                Text(
                    text = step.text,
                    style = MaterialTheme.typography.bodyLarge,
                    color = MaterialTheme.colorScheme.onSurface,
                )
                val beforeDisplay = step.beforeDisplay
                val afterDisplay = step.afterDisplay
                if (step.before != step.after) {
                    if (beforeDisplay != null && afterDisplay != null) {
                        Box(Modifier.horizontalScroll(rememberScrollState())) {
                            DisplayFormulaView(beforeDisplay, 20.sp, MaterialTheme.colorScheme.onSurfaceVariant)
                        }
                        Text(
                            text = "↓",
                            fontSize = 20.sp,
                            color = MaterialTheme.colorScheme.primary,
                            fontWeight = FontWeight.Bold,
                        )
                        Box(Modifier.horizontalScroll(rememberScrollState())) {
                            DisplayFormulaView(afterDisplay, 20.sp, MaterialTheme.colorScheme.primary)
                        }
                    } else {
                        RewriteTransition(
                            before = step.before,
                            after = step.after,
                            beforeFontSize = 20.sp,
                            afterFontSize = 20.sp,
                            afterColor = MaterialTheme.colorScheme.primary,
                        )
                    }
                }
            }
            VerificationFooter(step = step, strings = strings)
            Spacer(Modifier.height(24.dp))
        }
    }
}

@Composable
private fun TheoryFormula(theory: TheoryCardDto, strings: UiStrings) {
    if (theory.formulaSpans.isNotEmpty()) {
        Text(
            text = strings.whyFormula,
            style = MaterialTheme.typography.labelMedium,
            color = MaterialTheme.colorScheme.onSurfaceVariant,
        )
        TextSpansView(
            spans = theory.formulaSpans,
            textStyle = MaterialTheme.typography.bodyMedium,
            mathFontSize = 16.sp,
            textColor = MaterialTheme.colorScheme.onSurfaceVariant,
        )
    } else if (theory.formula.isNotBlank()) {
        Text(
            text = "${strings.whyFormula}: ${theory.formula}",
            style = MaterialTheme.typography.bodyMedium,
            color = MaterialTheme.colorScheme.onSurfaceVariant,
        )
    }
}

@Composable
private fun TheoryExample(theory: TheoryCardDto) {
    val before = theory.exampleBeforeDisplay
    val after = theory.exampleAfterDisplay
    val afterSpans = theory.exampleAfterSpans
    val showTransition = before != null && before != after && (after != null || afterSpans.isNotEmpty())
    if (showTransition) {
        Box(Modifier.horizontalScroll(rememberScrollState())) {
            DisplayFormulaView(before, 20.sp, MaterialTheme.colorScheme.onSurfaceVariant)
        }
        Text(
            text = "↓",
            fontSize = 20.sp,
            color = MaterialTheme.colorScheme.primary,
            fontWeight = FontWeight.Bold,
        )
    }
    when {
        showTransition && after != null -> Box(Modifier.horizontalScroll(rememberScrollState())) {
            DisplayFormulaView(after, 20.sp, MaterialTheme.colorScheme.primary)
        }
        afterSpans.isNotEmpty() -> TextSpansView(
            spans = afterSpans,
            textStyle = MaterialTheme.typography.bodyLarge,
            mathFontSize = 20.sp,
            textColor = MaterialTheme.colorScheme.primary,
        )
        after != null -> Box(Modifier.horizontalScroll(rememberScrollState())) {
            DisplayFormulaView(after, 20.sp, MaterialTheme.colorScheme.primary)
        }
        theory.exampleBefore.isNotBlank() &&
            theory.exampleAfter.isNotBlank() &&
            theory.exampleBefore != theory.exampleAfter -> RewriteTransition(
            before = theory.exampleBefore,
            after = theory.exampleAfter,
            beforeFontSize = 20.sp,
            afterFontSize = 20.sp,
            afterColor = MaterialTheme.colorScheme.primary,
        )
    }
}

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

internal fun whyVerificationText(step: StepCardDto, strings: UiStrings): String =
    step.confidenceLabel.ifBlank {
        if (step.confidence == "numeric") strings.verifiedNumeric else strings.verifiedProved
    }
