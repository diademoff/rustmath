package org.rustmath.ui.screens

import androidx.compose.foundation.background
import androidx.compose.foundation.horizontalScroll
import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.Row
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.rememberScrollState
import androidx.compose.foundation.shape.RoundedCornerShape
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.draw.clip
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.unit.dp
import androidx.compose.ui.unit.sp
import org.rustmath.model.DisplayNodeDto
import org.rustmath.model.RootCheckItemDto
import org.rustmath.model.RootVerdictDto
import org.rustmath.ui.i18n.UiStrings
import org.rustmath.ui.math.DisplayFormulaView

/** Candidate root verification with localized verdict badges and LHS/RHS substitution. */
@Composable
internal fun RootCheckView(checks: List<RootCheckItemDto>, strings: UiStrings) {
    Column(verticalArrangement = Arrangement.spacedBy(8.dp), modifier = Modifier.fillMaxWidth()) {
        checks.forEach { RootCheckRow(it, strings) }
    }
}

@Composable
private fun RootCheckRow(check: RootCheckItemDto, strings: UiStrings) {
    val scheme = MaterialTheme.colorScheme
    Column(verticalArrangement = Arrangement.spacedBy(4.dp), modifier = Modifier.fillMaxWidth()) {
        Row(
            verticalAlignment = Alignment.CenterVertically,
            horizontalArrangement = Arrangement.spacedBy(8.dp),
            modifier = Modifier.horizontalScroll(rememberScrollState()),
        ) {
            DisplayFormulaView(check.candidate, 16.sp, scheme.onSurface)
            VerdictBadge(check.verdict, strings)
        }
        val hasDetail = when (check.verdict) {
            RootVerdictDto.VALID, RootVerdictDto.EXTRANEOUS_MISMATCH ->
                check.lhsEval != null && check.rhsEval != null
            RootVerdictDto.DOMAIN_VIOLATION -> check.violatedGuard != null
        }
        if (hasDetail) {
            Row(
                verticalAlignment = Alignment.CenterVertically,
                horizontalArrangement = Arrangement.spacedBy(6.dp),
                modifier = Modifier.horizontalScroll(rememberScrollState()),
            ) {
                when (check.verdict) {
                    RootVerdictDto.VALID -> Evaluation(check.lhsEval, "=", check.rhsEval, scheme.onSurfaceVariant)
                    RootVerdictDto.EXTRANEOUS_MISMATCH -> Evaluation(check.lhsEval, "\u2260", check.rhsEval, scheme.error)
                    RootVerdictDto.DOMAIN_VIOLATION -> check.violatedGuard?.let {
                        DisplayFormulaView(it, 14.sp, scheme.error)
                    }
                }
            }
        }
    }
}

@Composable
private fun Evaluation(lhs: DisplayNodeDto?, operator: String, rhs: DisplayNodeDto?, color: Color) {
    lhs?.let { DisplayFormulaView(it, 14.sp, color) }
    Text(operator, style = MaterialTheme.typography.titleSmall, color = color)
    rhs?.let { DisplayFormulaView(it, 14.sp, color) }
}

@Composable
private fun VerdictBadge(verdict: RootVerdictDto, strings: UiStrings) {
    val scheme = MaterialTheme.colorScheme
    val label: String
    val container: Color
    val content: Color
    when (verdict) {
        RootVerdictDto.VALID -> {
            label = strings.rootCheckValid
            container = scheme.secondaryContainer
            content = scheme.onSecondaryContainer
        }

        RootVerdictDto.EXTRANEOUS_MISMATCH -> {
            label = strings.rootCheckExtraneous
            container = scheme.errorContainer
            content = scheme.onErrorContainer
        }

        RootVerdictDto.DOMAIN_VIOLATION -> {
            label = strings.rootCheckOutsideDomain
            container = scheme.tertiaryContainer
            content = scheme.onTertiaryContainer
        }
    }
    Text(
        text = label,
        style = MaterialTheme.typography.labelMedium,
        color = content,
        modifier = Modifier
            .clip(RoundedCornerShape(999.dp))
            .background(container)
            .padding(horizontal = 8.dp, vertical = 3.dp),
    )
}
