package org.rustmath.ui.screens.steps

import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.PaddingValues
import androidx.compose.foundation.layout.fillMaxSize
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.lazy.LazyColumn
import androidx.compose.foundation.lazy.rememberLazyListState
import androidx.compose.material3.HorizontalDivider
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableIntStateOf
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.remember
import androidx.compose.runtime.setValue
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.text.font.FontWeight
import org.rustmath.model.StepCardDto
import org.rustmath.model.SubProofDto
import org.rustmath.model.TheoryCardDto
import org.rustmath.ui.MathScroll
import org.rustmath.ui.i18n.UiStrings
import org.rustmath.ui.math.DisplayFormulaView
import org.rustmath.ui.theme.FluidEmphasis
import org.rustmath.ui.theme.FluidSpacing
import org.rustmath.ui.theme.MathTextSize
import org.rustmath.ui.theme.StepMetrics

@Composable
internal fun GuidedNestedStepsList(
    steps: List<StepCardDto>,
    proofHeader: SubProofDto?,
    theoryCards: Map<String, TheoryCardDto>?,
    strings: UiStrings,
    onOpenWhy: (StepCardDto) -> Unit,
    onPushDrilldown: (StepDrilldownTarget) -> Unit,
) {
    val rows = remember(steps, theoryCards) { StepSpineMapper.buildRows(steps, theoryCards) }
    var walk by remember(steps, proofHeader) { mutableStateOf(SpineWalkState.initial(rows, expandAll = false)) }
    var request by remember(steps, proofHeader) { mutableIntStateOf(0) }
    val listState = rememberLazyListState()
    val headerOffset = if (proofHeader != null) 1 else 0
    fun navigate(next: SpineWalkState) {
        request++
        walk = next
    }

    var clearance by remember(listState) { mutableStateOf(StepMetrics.GuideClearance) }
    WalkScrollEffect(listState, walk.target, request, headerOffset, headerOffset + rows.size, clearance)
    Box(modifier = Modifier.fillMaxSize()) {
        LazyColumn(
            state = listState,
            contentPadding = PaddingValues(top = FluidSpacing.Small, bottom = clearance),
            modifier = Modifier.fillMaxSize(),
        ) {
            if (proofHeader != null) {
                item(key = "subproof_header", contentType = "subproof_header") {
                    ProofHeader(proofHeader, showDivider = rows.isEmpty() || !walk.isStepExpanded(0))
                }
            }
            guidedRows(
                rows, "nested", strings, walk = { walk }, onNavigate = ::navigate,
                onCollapse = { walk = walk.collapse() }, onOpenWhy = onOpenWhy, onOpenDrilldown = onPushDrilldown,
            )
            if (proofHeader != null && proofHeader.answerSpans.isNotEmpty()) {
                item(key = "subproof_footer", contentType = "solution_footer") {
                    ProofFooter(
                        proofHeader, rows.size, walk, strings,
                        onFocus = { navigate(SpineWalkState(ActiveSpineTarget.Solution, 0)) },
                        onCollapse = { walk = walk.collapse() },
                    )
                }
            }
        }

        StepGuideControls(
            mode = walk.guideMode(rows, expandAll = false),
            strings = strings,
            onPrevious = { navigate(walk.retreat(rows)) },
            onNext = { navigate(walk.advance(rows)) },
            modifier = Modifier.align(Alignment.BottomCenter),
            onClearanceChange = { clearance = it },
        )
    }
}

@Composable
private fun ProofHeader(proofHeader: SubProofDto, showDivider: Boolean) {
    val scheme = MaterialTheme.colorScheme
    Column(
        verticalArrangement = Arrangement.spacedBy(FluidSpacing.Small),
        modifier = Modifier.fillMaxWidth().padding(horizontal = FluidSpacing.Screen, vertical = FluidSpacing.Medium),
    ) {
        if (proofHeader.methodLabel.isNotBlank()) {
            Text(proofHeader.methodLabel, style = MaterialTheme.typography.labelLarge, color = scheme.primary)
        }
        MathScroll {
            DisplayFormulaView(
                node = proofHeader.problemDisplay,
                fontSize = MathTextSize.Preview,
                textColor = scheme.onSurface,
                fontWeight = FontWeight.Bold,
                showDiffHighlights = false,
            )
        }
    }
    if (showDivider) {
        HorizontalDivider(
            color = scheme.outlineVariant.copy(alpha = FluidEmphasis.Divider),
            modifier = Modifier.padding(horizontal = FluidSpacing.Screen),
        )
    }
}

@Composable
private fun ProofFooter(
    proofHeader: SubProofDto,
    stepCount: Int,
    walk: SpineWalkState,
    strings: UiStrings,
    onFocus: () -> Unit,
    onCollapse: () -> Unit,
) {
    SolutionFooterRow(
        answer = "",
        answerSpans = proofHeader.answerSpans,
        alternativeForms = emptyList(),
        domain = proofHeader.domain,
        domainSpans = proofHeader.domainSpans,
        verified = proofHeader.confidence.isNotBlank(),
        confidence = proofHeader.confidence,
        confidenceLabel = proofHeader.confidenceLabel,
        verifiedStepCount = stepCount,
        isSpotlighted = walk.isSolutionFocused(),
        isDimmed = walk.hasSpotlight() && !walk.isSolutionFocused(),
        strings = strings,
        onClick = onFocus,
        onDismissSpotlight = onCollapse,
    )
}
