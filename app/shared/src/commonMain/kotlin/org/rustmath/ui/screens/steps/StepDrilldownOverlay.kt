package org.rustmath.ui.screens.steps

import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.PaddingValues
import androidx.compose.foundation.layout.fillMaxSize
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.statusBarsPadding
import androidx.compose.foundation.lazy.LazyColumn
import androidx.compose.material3.ExperimentalMaterial3Api
import androidx.compose.material3.HorizontalDivider
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Scaffold
import androidx.compose.runtime.Composable
import androidx.compose.ui.Modifier
import org.rustmath.model.ConditionalBranchDto
import org.rustmath.model.StepCardDto
import org.rustmath.model.TheoryCardDto
import org.rustmath.ui.components.CloseIconButton
import org.rustmath.ui.components.StepTopBar
import org.rustmath.ui.i18n.UiStrings
import org.rustmath.ui.theme.FluidEmphasis
import org.rustmath.ui.theme.FluidSpacing

/** Guards nested drill-down recursion depth. */
internal const val MAX_DRILLDOWN_DEPTH = 4

/**
 * Full-width Material 3 slide-over overlay displaying a third-level derivation breakdown
 * ("Explain how ->"): sub-proofs, case splits, multi-line calculations, or deeper substeps.
 */
@OptIn(ExperimentalMaterial3Api::class)
@Composable
internal fun StepDrilldownOverlay(
    target: StepDrilldownTarget,
    depth: Int,
    strings: UiStrings,
    onPop: () -> Unit,
    onCloseAll: () -> Unit,
    onOpenWhy: (StepCardDto) -> Unit,
    onPushDrilldown: (StepDrilldownTarget) -> Unit,
    modifier: Modifier = Modifier,
    branches: List<ConditionalBranchDto> = emptyList(),
    theoryCards: Map<String, TheoryCardDto>? = null,
) {
    val scheme = MaterialTheme.colorScheme
    val pushIfAllowed: (StepDrilldownTarget) -> Unit = { next ->
        if (depth < MAX_DRILLDOWN_DEPTH) onPushDrilldown(next)
    }

    Scaffold(
        modifier = modifier.fillMaxSize().statusBarsPadding(),
        containerColor = scheme.background,
        topBar = { DrilldownTopBar(target, depth, strings, onPop, onCloseAll) },
    ) { padding ->
        Box(modifier = Modifier.fillMaxSize().padding(padding)) {
            when (target) {
                is StepDrilldownTarget.SubProofTarget -> GuidedNestedStepsList(
                    target.proof.steps, target.proof, theoryCards, strings, onOpenWhy, pushIfAllowed,
                )
                is StepDrilldownTarget.NestedStepsTarget -> GuidedNestedStepsList(
                    target.steps, null, theoryCards, strings, onOpenWhy, pushIfAllowed,
                )
                is StepDrilldownTarget.CaseSplitTarget -> CaseSplitDrilldownContent(
                    detail = target.detail,
                    branches = branches,
                    theoryCards = theoryCards,
                    strings = strings,
                    onOpenWhy = onOpenWhy,
                    onPushDrilldown = pushIfAllowed,
                )
                is StepDrilldownTarget.CalculationsTarget -> LazyColumn(
                    contentPadding = PaddingValues(FluidSpacing.Screen),
                    modifier = Modifier.fillMaxSize(),
                ) {
                    item(key = "calc_lines", contentType = "calc_lines") { CalculationLinesBlock(target.lines) }
                }
            }
        }
    }
}

@OptIn(ExperimentalMaterial3Api::class)
@Composable
private fun DrilldownTopBar(
    target: StepDrilldownTarget,
    depth: Int,
    strings: UiStrings,
    onPop: () -> Unit,
    onCloseAll: () -> Unit,
) {
    val scheme = MaterialTheme.colorScheme
    Column {
        StepTopBar(target.fallbackTitle.ifBlank { strings.stepDetailsTitle }, strings, onPop) {
            if (depth > 1) CloseIconButton(strings.close, onCloseAll)
        }
        HorizontalDivider(color = scheme.outlineVariant.copy(alpha = FluidEmphasis.Divider))
    }
}
