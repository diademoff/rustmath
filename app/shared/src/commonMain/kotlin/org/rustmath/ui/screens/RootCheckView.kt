package org.rustmath.ui.screens

import androidx.compose.foundation.horizontalScroll
import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.Row
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.rememberScrollState
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.graphics.Color
import org.rustmath.model.DisplayNodeDto
import org.rustmath.model.RootCheckItemDto
import org.rustmath.model.RootVerdictDto
import org.rustmath.ui.MathLayout
import org.rustmath.ui.components.StatusBadge
import org.rustmath.ui.i18n.UiStrings
import org.rustmath.ui.math.DisplayFormulaView
import org.rustmath.ui.theme.FluidSemanticColors
import org.rustmath.ui.theme.FluidSpacing
import org.rustmath.ui.theme.FluidTone
import org.rustmath.ui.theme.LocalSemanticColors
import org.rustmath.ui.theme.MathTextSize

/** Candidate root verification with localized verdict badges and LHS/RHS substitution. */
@Composable
internal fun RootCheckView(checks: List<RootCheckItemDto>, strings: UiStrings) {
    Column(verticalArrangement = Arrangement.spacedBy(FluidSpacing.Small), modifier = Modifier.fillMaxWidth()) {
        checks.forEach { RootCheckRow(it, strings) }
    }
}

@Composable
private fun RootCheckRow(check: RootCheckItemDto, strings: UiStrings) {
    val tone = LocalSemanticColors.current.verdictTone(check.verdict)
    val label = when (check.verdict) {
        RootVerdictDto.VALID -> strings.rootCheckValid
        RootVerdictDto.EXTRANEOUS_MISMATCH -> strings.rootCheckExtraneous
        RootVerdictDto.DOMAIN_VIOLATION -> strings.rootCheckOutsideDomain
    }
    Column(verticalArrangement = Arrangement.spacedBy(FluidSpacing.Tight), modifier = Modifier.fillMaxWidth()) {
        Row(
            verticalAlignment = Alignment.CenterVertically,
            horizontalArrangement = Arrangement.spacedBy(FluidSpacing.Small),
            modifier = Modifier.horizontalScroll(rememberScrollState()),
        ) {
            DisplayFormulaView(check.candidate, MathTextSize.Inline, MaterialTheme.colorScheme.onSurface)
            StatusBadge(label, tone)
        }
        val hasDetail = when (check.verdict) {
            RootVerdictDto.VALID, RootVerdictDto.EXTRANEOUS_MISMATCH ->
                check.lhsEval != null && check.rhsEval != null
            RootVerdictDto.DOMAIN_VIOLATION -> check.violatedGuard != null
        }
        if (hasDetail) MathLayout {
            Row(
                verticalAlignment = Alignment.CenterVertically,
                horizontalArrangement = Arrangement.spacedBy(FluidSpacing.Small),
                modifier = Modifier.horizontalScroll(rememberScrollState()),
            ) {
                when (check.verdict) {
                    RootVerdictDto.VALID -> Evaluation(check.lhsEval, "=", check.rhsEval, tone.ink)
                    RootVerdictDto.EXTRANEOUS_MISMATCH -> Evaluation(check.lhsEval, "\u2260", check.rhsEval, tone.ink)
                    RootVerdictDto.DOMAIN_VIOLATION -> check.violatedGuard?.let {
                        DisplayFormulaView(it, MathTextSize.Detail, tone.ink)
                    }
                }
            }
        }
    }
}

@Composable
private fun Evaluation(lhs: DisplayNodeDto?, operator: String, rhs: DisplayNodeDto?, color: Color) {
    lhs?.let { DisplayFormulaView(it, MathTextSize.Detail, color) }
    Text(operator, style = MaterialTheme.typography.titleSmall, color = color)
    rhs?.let { DisplayFormulaView(it, MathTextSize.Detail, color) }
}

internal fun FluidSemanticColors.verdictTone(verdict: RootVerdictDto): FluidTone = when (verdict) {
    RootVerdictDto.VALID -> success
    RootVerdictDto.EXTRANEOUS_MISMATCH -> error
    RootVerdictDto.DOMAIN_VIOLATION -> warning
}
