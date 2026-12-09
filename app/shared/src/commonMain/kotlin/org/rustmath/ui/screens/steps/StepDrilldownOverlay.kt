package org.rustmath.ui.screens.steps

import androidx.compose.foundation.horizontalScroll
import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.PaddingValues
import androidx.compose.foundation.layout.Spacer
import androidx.compose.foundation.layout.fillMaxSize
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.height
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.size
import androidx.compose.foundation.layout.statusBarsPadding
import androidx.compose.foundation.lazy.LazyColumn
import androidx.compose.foundation.lazy.items
import androidx.compose.foundation.lazy.rememberLazyListState
import androidx.compose.foundation.rememberScrollState
import androidx.compose.foundation.shape.RoundedCornerShape
import androidx.compose.material3.ExperimentalMaterial3Api
import androidx.compose.material3.HorizontalDivider
import androidx.compose.material3.Icon
import androidx.compose.material3.IconButton
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Scaffold
import androidx.compose.material3.Surface
import androidx.compose.material3.Text
import androidx.compose.material3.TopAppBar
import androidx.compose.material3.TopAppBarDefaults
import androidx.compose.runtime.Composable
import androidx.compose.runtime.LaunchedEffect
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.remember
import androidx.compose.runtime.setValue
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.platform.LocalDensity
import androidx.compose.ui.text.font.FontWeight
import androidx.compose.ui.text.style.TextOverflow
import androidx.compose.ui.unit.dp
import androidx.compose.ui.unit.sp
import org.rustmath.model.BranchConnectorDto
import org.rustmath.model.CaseItemDto
import org.rustmath.model.ConditionalBranchDto
import org.rustmath.model.StepCardDto
import org.rustmath.model.StepDetailDto
import org.rustmath.model.SubProofDto
import org.rustmath.model.TextSpanDto
import org.rustmath.model.TheoryCardDto
import org.rustmath.ui.i18n.UiStrings
import org.rustmath.ui.icons.RustMathIcons
import org.rustmath.ui.math.DisplayFormulaView
import org.rustmath.ui.math.TextSpansView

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
        topBar = {
            Column {
                TopAppBar(
                    colors = TopAppBarDefaults.topAppBarColors(containerColor = scheme.background),
                    navigationIcon = {
                        IconButton(onClick = onPop, modifier = Modifier.size(48.dp)) {
                            Icon(RustMathIcons.ArrowBack, contentDescription = strings.previousStep)
                        }
                    },
                    title = {
                        Text(
                            text = target.fallbackTitle.ifBlank { strings.stepDetailsTitle },
                            style = MaterialTheme.typography.titleMedium,
                            maxLines = 1,
                            overflow = TextOverflow.Ellipsis,
                        )
                    },
                    actions = {
                        if (depth > 1) {
                            IconButton(onClick = onCloseAll, modifier = Modifier.size(48.dp)) {
                                Icon(RustMathIcons.Close, contentDescription = strings.closeStepLabel)
                            }
                        }
                    },
                )
                HorizontalDivider(color = scheme.outlineVariant.copy(alpha = 0.5f))
            }
        },
    ) { padding ->
        Box(modifier = Modifier.fillMaxSize().padding(padding)) {
            when (target) {
                is StepDrilldownTarget.SubProofTarget -> GuidedNestedStepsList(
                    steps = target.proof.steps,
                    proofHeader = target.proof,
                    theoryCards = theoryCards,
                    strings = strings,
                    onOpenWhy = onOpenWhy,
                    onPushDrilldown = pushIfAllowed,
                )
                is StepDrilldownTarget.NestedStepsTarget -> GuidedNestedStepsList(
                    steps = target.steps,
                    proofHeader = null,
                    theoryCards = theoryCards,
                    strings = strings,
                    onOpenWhy = onOpenWhy,
                    onPushDrilldown = pushIfAllowed,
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
                    contentPadding = PaddingValues(16.dp),
                    modifier = Modifier.fillMaxSize(),
                ) {
                    item { CalculationLinesBlock(target.lines) }
                }
            }
        }
    }
}

@Composable
private fun GuidedNestedStepsList(
    steps: List<StepCardDto>,
    proofHeader: SubProofDto?,
    theoryCards: Map<String, TheoryCardDto>?,
    strings: UiStrings,
    onOpenWhy: (StepCardDto) -> Unit,
    onPushDrilldown: (StepDrilldownTarget) -> Unit,
) {
    val scheme = MaterialTheme.colorScheme
    val rows = remember(steps, theoryCards) { StepSpineMapper.buildRows(steps, theoryCards) }
    var walk by remember(steps, proofHeader) { mutableStateOf(SpineWalkState.initial(rows, expandAll = false)) }
    var userNavigated by remember(steps, proofHeader) { mutableStateOf(false) }
    val listState = rememberLazyListState()
    val density = LocalDensity.current
    val bottomReservePx = with(density) { 108.dp.roundToPx() }
    val topMarginPx = with(density) { 8.dp.roundToPx() }
    val headerOffset = if (proofHeader != null) 1 else 0

    LaunchedEffect(walk.target, userNavigated) {
        if (!userNavigated) return@LaunchedEffect
        val targetIndex = when (val target = walk.target) {
            is ActiveSpineTarget.Step -> headerOffset + target.index
            ActiveSpineTarget.Solution -> headerOffset + rows.size
            ActiveSpineTarget.None -> null
        }
        if (targetIndex != null) {
            listState.ensureItemComfortablyVisible(targetIndex, bottomReservePx, topMarginPx)
        }
    }

    Box(modifier = Modifier.fillMaxSize()) {
        LazyColumn(
            state = listState,
            contentPadding = PaddingValues(top = 8.dp, bottom = 96.dp),
            modifier = Modifier.fillMaxSize(),
        ) {
            if (proofHeader != null) {
                item(key = "subproof_header") {
                    Column(
                        verticalArrangement = Arrangement.spacedBy(6.dp),
                        modifier = Modifier.fillMaxWidth().padding(horizontal = 16.dp, vertical = 12.dp),
                    ) {
                        if (proofHeader.methodLabel.isNotBlank()) {
                            Text(proofHeader.methodLabel, style = MaterialTheme.typography.labelLarge, color = scheme.primary)
                        }
                        Box(Modifier.horizontalScroll(rememberScrollState())) {
                            DisplayFormulaView(
                                node = proofHeader.problemDisplay,
                                fontSize = 22.sp,
                                textColor = scheme.onSurface,
                                fontWeight = FontWeight.Bold,
                                showDiffHighlights = false,
                            )
                        }
                    }
                    if (rows.isEmpty() || !walk.isStepExpanded(0)) {
                        HorizontalDivider(
                            color = scheme.outlineVariant.copy(alpha = 0.45f),
                            modifier = Modifier.padding(horizontal = 16.dp),
                        )
                    }
                }
            }

            items(rows, key = { "nested_${it.index}" }) { row ->
                val expanded = walk.isStepExpanded(row.index)
                VerticalStepRow(
                    row = row,
                    isExpanded = expanded,
                    isDimmed = walk.hasSpotlight() && !expanded,
                    activeSlideIndex = walk.activeSubstepFor(row.index, row.slides.size),
                    hasNextMainStep = row.index < rows.lastIndex,
                    showCloseButton = true,
                    strings = strings,
                    onExpand = { userNavigated = true; walk = walk.openStep(row.index, rows) },
                    onCollapse = { walk = walk.collapse() },
                    onSelectSlide = { sub -> userNavigated = true; walk = walk.selectSubstep(row.index, sub, rows) },
                    onAdvancePastLastSlide = { userNavigated = true; walk = walk.advance(rows) },
                    onOpenWhy = onOpenWhy,
                    onOpenDrilldown = onPushDrilldown,
                )
            }

            if (proofHeader != null && proofHeader.answerSpans.isNotEmpty()) {
                item(key = "subproof_footer") {
                    SolutionFooterRow(
                        answer = "",
                        answerSpans = proofHeader.answerSpans,
                        alternativeForms = emptyList(),
                        domain = proofHeader.domain,
                        domainSpans = proofHeader.domainSpans,
                        verified = proofHeader.confidence.isNotBlank(),
                        confidence = proofHeader.confidence,
                        confidenceLabel = proofHeader.confidenceLabel,
                        verifiedStepCount = rows.size,
                        isSpotlighted = walk.isSolutionFocused(),
                        isDimmed = walk.hasSpotlight() && !walk.isSolutionFocused(),
                        strings = strings,
                        onClick = { userNavigated = true; walk = SpineWalkState(ActiveSpineTarget.Solution, 0) },
                        onDismissSpotlight = { walk = walk.collapse() },
                    )
                }
            }
        }

        StepGuideControls(
            mode = walk.guideMode(rows, expandAll = false),
            strings = strings,
            onPrevious = { userNavigated = true; walk = walk.retreat(rows) },
            onNext = { userNavigated = true; walk = walk.advance(rows) },
            modifier = Modifier.align(Alignment.BottomCenter),
        )
    }
}

@Composable
private fun CaseSplitDrilldownContent(
    detail: StepDetailDto.CaseSplit,
    branches: List<ConditionalBranchDto>,
    theoryCards: Map<String, TheoryCardDto>?,
    strings: UiStrings,
    onOpenWhy: (StepCardDto) -> Unit,
    onPushDrilldown: (StepDrilldownTarget) -> Unit,
) {
    val connector = if (detail.connector == BranchConnectorDto.OR) "∨" else "∧"
    LazyColumn(
        contentPadding = PaddingValues(horizontal = 16.dp, vertical = 14.dp),
        verticalArrangement = Arrangement.spacedBy(12.dp),
        modifier = Modifier.fillMaxSize(),
    ) {
        detail.items.forEachIndexed { idx, item ->
            if (idx > 0) {
                item(key = "conn_$idx") {
                    Text(connector, style = MaterialTheme.typography.titleMedium, color = MaterialTheme.colorScheme.primary)
                }
            }
            item(key = "case_$idx") {
                CaseItemBlock(item, branches, theoryCards, 0, false, strings, onOpenWhy, onPushDrilldown)
            }
        }
        item { Spacer(Modifier.height(24.dp)) }
    }
}

@Composable
private fun CaseItemBlock(
    item: CaseItemDto,
    branches: List<ConditionalBranchDto>,
    theoryCards: Map<String, TheoryCardDto>?,
    depth: Int,
    suppressLeafCondition: Boolean,
    strings: UiStrings,
    onOpenWhy: (StepCardDto) -> Unit,
    onPushDrilldown: (StepDrilldownTarget) -> Unit,
) {
    val scheme = MaterialTheme.colorScheme
    when (item) {
        is CaseItemDto.Branch -> Surface(
            shape = RoundedCornerShape(14.dp),
            color = scheme.surfaceContainerLow,
            modifier = Modifier.fillMaxWidth(),
        ) {
            Column(verticalArrangement = Arrangement.spacedBy(8.dp), modifier = Modifier.padding(14.dp)) {
                item.guard?.let { guard ->
                    Box(Modifier.horizontalScroll(rememberScrollState())) {
                        DisplayFormulaView(guard, 16.sp, scheme.primary)
                    }
                }
                CaseStepsColumn(item.subproof.steps, theoryCards, strings, onOpenWhy, onPushDrilldown)
                if (item.subproof.answerSpans.isNotEmpty()) {
                    TextSpansView(
                        spans = item.subproof.answerSpans,
                        textStyle = MaterialTheme.typography.titleMedium,
                        mathFontSize = 18.sp,
                        textColor = scheme.primary,
                        mathFontWeight = FontWeight.Bold,
                    )
                }
            }
        }

        is CaseItemDto.Group -> Column(verticalArrangement = Arrangement.spacedBy(8.dp), modifier = Modifier.fillMaxWidth()) {
            val hasGuard = item.guard.isNotEmpty()
            if (hasGuard) {
                TextSpansView(item.guard, MaterialTheme.typography.labelLarge, 16.sp, scheme.primary)
            }
            if (depth < MAX_DRILLDOWN_DEPTH) {
                item.children.forEach { CaseItemBlock(it, branches, theoryCards, depth + 1, hasGuard, strings, onOpenWhy, onPushDrilldown) }
            }
        }

        is CaseItemDto.ConditionalLeaf -> {
            val branch = branches.getOrNull(item.branchIndex)
            if (branch != null) {
                ConditionalLeafCard(branch, theoryCards, suppressLeafCondition, strings, onOpenWhy, onPushDrilldown)
            } else {
                Text("#${item.branchIndex + 1}", style = MaterialTheme.typography.labelMedium, color = scheme.onSurfaceVariant)
            }
        }
    }
}

@Composable
private fun ConditionalLeafCard(
    branch: ConditionalBranchDto,
    theoryCards: Map<String, TheoryCardDto>?,
    suppressCondition: Boolean,
    strings: UiStrings,
    onOpenWhy: (StepCardDto) -> Unit,
    onPushDrilldown: (StepDrilldownTarget) -> Unit,
) {
    val scheme = MaterialTheme.colorScheme
    Surface(
        shape = RoundedCornerShape(14.dp),
        color = scheme.surfaceContainerLow,
        modifier = Modifier.fillMaxWidth(),
    ) {
        Column(verticalArrangement = Arrangement.spacedBy(8.dp), modifier = Modifier.padding(14.dp)) {
            if (!suppressCondition && branch.conditionSpans.isNotEmpty()) {
                TextSpansView(branch.conditionSpans, MaterialTheme.typography.labelLarge, 16.sp, scheme.primary)
            }
            CaseStepsColumn(branch.steps, theoryCards, strings, onOpenWhy, onPushDrilldown)
            if (branch.answerSpans.isNotEmpty()) {
                TextSpansView(
                    spans = branch.answerSpans,
                    textStyle = MaterialTheme.typography.titleMedium,
                    mathFontSize = 18.sp,
                    textColor = scheme.primary,
                    mathFontWeight = FontWeight.Bold,
                )
            }
            if (branch.domainSpans.isNotEmpty()) {
                TextSpansView(
                    spans = listOf(TextSpanDto.Text("${strings.domainLabel}: ")) + branch.domainSpans,
                    textStyle = MaterialTheme.typography.bodySmall,
                    mathFontSize = 14.sp,
                    textColor = scheme.onSurfaceVariant,
                    showDiffHighlights = false,
                )
            } else if (branch.domain.isNotBlank()) {
                Text("${strings.domainLabel}: ${branch.domain}", style = MaterialTheme.typography.bodySmall, color = scheme.onSurfaceVariant)
            }
        }
    }
}

@Composable
private fun CaseStepsColumn(
    steps: List<StepCardDto>,
    theoryCards: Map<String, TheoryCardDto>?,
    strings: UiStrings,
    onOpenWhy: (StepCardDto) -> Unit,
    onPushDrilldown: (StepDrilldownTarget) -> Unit,
) {
    val subRows = remember(steps, theoryCards) { StepSpineMapper.buildRows(steps, theoryCards) }
    subRows.forEach { row ->
        VerticalStepRow(
            row = row,
            isExpanded = true,
            isDimmed = false,
            activeSlideIndex = 0,
            hasNextMainStep = false,
            showCloseButton = false,
            strings = strings,
            onExpand = {},
            onCollapse = {},
            onSelectSlide = {},
            onAdvancePastLastSlide = {},
            onOpenWhy = onOpenWhy,
            onOpenDrilldown = onPushDrilldown,
        )
    }
}
