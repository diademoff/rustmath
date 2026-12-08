package org.rustmath.ui.screens

import androidx.compose.foundation.background
import androidx.compose.foundation.clickable
import androidx.compose.foundation.horizontalScroll
import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.IntrinsicSize
import androidx.compose.foundation.layout.PaddingValues
import androidx.compose.foundation.layout.Row
import androidx.compose.foundation.layout.Spacer
import androidx.compose.foundation.layout.fillMaxHeight
import androidx.compose.foundation.layout.fillMaxSize
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.height
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.size
import androidx.compose.foundation.layout.width
import androidx.compose.foundation.lazy.LazyColumn
import androidx.compose.foundation.lazy.items
import androidx.compose.foundation.rememberScrollState
import androidx.compose.foundation.shape.RoundedCornerShape
import androidx.compose.material3.DropdownMenu
import androidx.compose.material3.DropdownMenuItem
import androidx.compose.material3.ExperimentalMaterial3Api
import androidx.compose.material3.FilterChip
import androidx.compose.material3.Icon
import androidx.compose.material3.IconButton
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.ModalBottomSheet
import androidx.compose.material3.Scaffold
import androidx.compose.material3.Surface
import androidx.compose.material3.Text
import androidx.compose.material3.TextButton
import androidx.compose.material3.TopAppBar
import androidx.compose.material3.TopAppBarDefaults
import androidx.compose.runtime.Composable
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.remember
import androidx.compose.runtime.setValue
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.draw.clip
import androidx.compose.ui.unit.dp
import androidx.compose.ui.unit.sp
import org.rustmath.export.SolutionExporter
import org.rustmath.model.ConditionalBranchDto
import org.rustmath.model.PropertySectionDto
import org.rustmath.model.SolveResponse
import org.rustmath.model.StepCardDto
import org.rustmath.model.TextSpanDto
import org.rustmath.state.StepDetailLevel
import org.rustmath.ui.i18n.UiStrings
import org.rustmath.ui.icons.RustMathIcons
import org.rustmath.ui.math.TextSpansView
import org.rustmath.ui.plot.InteractivePlotCard

private data class MethodOption(
    val methodId: String, val label: String, val answer: String, val answerSpans: List<TextSpanDto>,
    val alternativeForms: List<String>, val domain: String, val verified: Boolean, val confidence: String, val confidenceLabel: String,
    val branches: List<ConditionalBranchDto>, val structuredSections: List<PropertySectionDto>, val steps: List<StepCardDto>,
)

@OptIn(ExperimentalMaterial3Api::class)
@Composable
fun StepsScreen(
    response: SolveResponse,
    selectedMethodIndex: Int,
    strings: UiStrings,
    onSelectMethod: (Int) -> Unit,
    onCopySolution: (String) -> Unit,
    onBack: () -> Unit,
    modifier: Modifier = Modifier,
    expandAllSubstepsByDefault: Boolean = false,
    stepDetailLevel: StepDetailLevel = if (expandAllSubstepsByDefault) StepDetailLevel.DETAILED else StepDetailLevel.STANDARD,
    onStepDetailLevelChange: ((StepDetailLevel) -> Unit)? = null,
    onOpenInEditor: ((String) -> Unit)? = null,
) {
    val methods = remember(response) { buildMethods(response) }
    val safeIdx = selectedMethodIndex.coerceIn(0, methods.lastIndex.coerceAtLeast(0))
    val method = methods[safeIdx]
    var focusMode by remember { mutableStateOf(false) }
    var focused by remember(safeIdx) { mutableStateOf(0) }
    var localDetailLevel by remember(stepDetailLevel) { mutableStateOf(stepDetailLevel) }
    val effectiveDetail = if (onStepDetailLevelChange != null) stepDetailLevel else localDetailLevel
    val expandSubsteps = effectiveDetail == StepDetailLevel.DETAILED
    val showAccordions = effectiveDetail != StepDetailLevel.BRIEF
    var showPicker by remember { mutableStateOf(false) }
    var exportMenuOpen by remember { mutableStateOf(false) }
    var whyStep by remember { mutableStateOf<StepCardDto?>(null) }

    Scaffold(
        modifier = modifier.fillMaxSize(),
        containerColor = MaterialTheme.colorScheme.background,
        topBar = {
            TopAppBar(
                colors = TopAppBarDefaults.topAppBarColors(containerColor = MaterialTheme.colorScheme.background),
                navigationIcon = { IconButton(onClick = onBack) { Icon(RustMathIcons.ArrowBack, contentDescription = "Back") } },
                title = { Text(strings.stepsTitle, style = MaterialTheme.typography.titleLarge) },
                actions = {
                    if (onOpenInEditor != null && response.editorProtocol.isNotBlank()) {
                        TextButton(onClick = { onOpenInEditor(response.editorProtocol) }) {
                            Text(strings.openInEditor, style = MaterialTheme.typography.labelLarge)
                        }
                    }
                    Box {
                        IconButton(onClick = { exportMenuOpen = true }) {
                            Icon(RustMathIcons.Copy, contentDescription = strings.copy)
                        }
                        DropdownMenu(expanded = exportMenuOpen, onDismissRequest = { exportMenuOpen = false }) {
                            DropdownMenuItem(
                                text = { Text(strings.exportUnicode) },
                                onClick = {
                                    onCopySolution(SolutionExporter.exportUnicode(response, safeIdx, strings))
                                    exportMenuOpen = false
                                },
                            )
                            DropdownMenuItem(
                                text = { Text(strings.exportMarkdown) },
                                onClick = {
                                    onCopySolution(SolutionExporter.exportMarkdown(response, safeIdx, strings))
                                    exportMenuOpen = false
                                },
                            )
                            DropdownMenuItem(
                                text = { Text(strings.exportLatex) },
                                onClick = {
                                    onCopySolution(SolutionExporter.exportLatex(response, safeIdx, strings))
                                    exportMenuOpen = false
                                },
                            )
                        }
                    }
                },
            )
        },
        bottomBar = {
            if (focusMode && method.steps.isNotEmpty()) {
                FocusModeView(
                    currentIndex = focused,
                    total = method.steps.size,
                    strings = strings,
                    onPrevious = { if (focused > 0) focused-- },
                    onNext = { if (focused < method.steps.lastIndex) focused++ else focusMode = false },
                )
            }
        },
    ) { padding ->
        LazyColumn(
            contentPadding = PaddingValues(horizontal = 16.dp, vertical = 8.dp),
            verticalArrangement = Arrangement.spacedBy(12.dp),
            modifier = Modifier.fillMaxSize().padding(padding),
        ) {
            item { AnswerCard(method, response, strings) }
            response.plot?.let { plot ->
                item(key = "interactive_plot_${plot.kind.name}_${plot.title}") {
                    InteractivePlotCard(plot = plot, strings = strings)
                }
            }
            item {
                MethodHeader(
                    methods = methods,
                    method = method,
                    safeIdx = safeIdx,
                    focusMode = focusMode,
                    detailLevel = effectiveDetail,
                    strings = strings,
                    onSelectMethod = onSelectMethod,
                    onOpenPicker = { showPicker = true },
                    onModeChange = { focusMode = it; if (it) focused = 0 },
                    onDetailChange = { level ->
                        localDetailLevel = level
                        onStepDetailLevelChange?.invoke(level)
                    },
                )
            }
            if (method.structuredSections.isNotEmpty()) item {
                StructuredSectionsView(method.structuredSections, expandSubsteps)
            }
            if (method.branches.isNotEmpty()) item {
                ConditionalBranchesView(method.branches, strings, expandSubsteps, onOpenWhy = { whyStep = it })
            }

            val visible = if (focusMode && method.steps.isNotEmpty()) {
                listOf(method.steps[focused.coerceIn(0, method.steps.lastIndex)])
            } else {
                method.steps
            }
            items(visible, key = { "${method.methodId}_${it.index}_${effectiveDetail.name}" }) { step ->
                StepCardView(
                    step = step,
                    strings = strings,
                    expandAllByDefault = expandSubsteps,
                    showDetails = showAccordions,
                    showBefore = focusMode,
                    onOpenWhy = { whyStep = it },
                )
            }
            item { Spacer(Modifier.height(16.dp)) }
        }
    }
    if (showPicker) {
        MethodPicker(methods, safeIdx, strings, { onSelectMethod(it); showPicker = false }) { showPicker = false }
    }
    whyStep?.let { WhySheet(it, response.theoryCards, strings) { whyStep = null } }
}
private fun buildMethods(r: SolveResponse): List<MethodOption> =
    listOf(MethodOption(r.methodId, r.methodLabel.ifBlank { r.methodId }, r.answer, r.answerSpans, r.alternativeForms, r.domain, r.verified, r.confidence, r.confidenceLabel, r.branches, r.structuredSections, r.steps)) +
        r.alternatives.map { a ->
            MethodOption(a.methodId, a.methodLabel.ifBlank { a.methodId }, a.answer, a.answerSpans, a.alternativeForms, a.domain, a.verified, a.confidence, a.confidenceLabel, a.branches, a.structuredSections, a.steps)
        }

@Composable
private fun AnswerCard(method: MethodOption, response: SolveResponse, strings: UiStrings) {
    Surface(
        shape = RoundedCornerShape(14.dp),
        color = MaterialTheme.colorScheme.surfaceContainerLow,
        modifier = Modifier.fillMaxWidth(),
    ) {
        Row(Modifier.height(IntrinsicSize.Min)) {
            Box(Modifier.width(4.dp).fillMaxHeight().background(MaterialTheme.colorScheme.primary))
            Column(
                verticalArrangement = Arrangement.spacedBy(6.dp),
                modifier = Modifier.fillMaxWidth().padding(16.dp),
            ) {
                Row(Modifier.fillMaxWidth(), horizontalArrangement = Arrangement.SpaceBetween, verticalAlignment = Alignment.CenterVertically) {
                    Text(strings.answerLabel, style = MaterialTheme.typography.labelLarge, color = MaterialTheme.colorScheme.primary)
                    VerificationBadge(method.confidence.ifBlank { response.verify.overallConfidence }, strings)
                }
                AnswerBody(method)
                if (method.verified) Text(method.confidenceLabel.ifBlank { strings.verifiedProved }, style = MaterialTheme.typography.labelMedium, color = MaterialTheme.colorScheme.primary)
                if (method.alternativeForms.isNotEmpty()) Text("${strings.alternateForms}: ${method.alternativeForms.joinToString("  ·  ")}", style = MaterialTheme.typography.bodyMedium, color = MaterialTheme.colorScheme.onSurfaceVariant)
                val domain = method.domain.ifBlank { response.domain }
                if (domain.isNotBlank()) Text("${strings.domainLabel}: $domain", style = MaterialTheme.typography.bodyMedium, color = MaterialTheme.colorScheme.onSurfaceVariant)
                Text(strings.verifiedStepsCount(method.steps.size.coerceAtLeast(if (method.methodId == response.methodId) response.verify.stepCount else 0)), style = MaterialTheme.typography.labelMedium, color = MaterialTheme.colorScheme.onSurfaceVariant)
            }
        }
    }
}
@Composable
private fun AnswerBody(method: MethodOption) {
    if (method.answerSpans.isNotEmpty()) {
        TextSpansView(method.answerSpans, MaterialTheme.typography.titleMedium, 22.sp, MaterialTheme.colorScheme.onSurface)
    } else {
        Text(method.answer, style = MaterialTheme.typography.titleMedium, color = MaterialTheme.colorScheme.onSurface)
    }
}
@Composable
private fun MethodHeader(
    methods: List<MethodOption>,
    method: MethodOption,
    safeIdx: Int,
    focusMode: Boolean,
    detailLevel: StepDetailLevel,
    strings: UiStrings,
    onSelectMethod: (Int) -> Unit,
    onOpenPicker: () -> Unit,
    onModeChange: (Boolean) -> Unit,
    onDetailChange: (StepDetailLevel) -> Unit,
) {
    Column(verticalArrangement = Arrangement.spacedBy(8.dp)) {
        Row(Modifier.fillMaxWidth(), horizontalArrangement = Arrangement.SpaceBetween, verticalAlignment = Alignment.CenterVertically) {
            Text(strings.chooseMethod, style = MaterialTheme.typography.labelLarge, color = MaterialTheme.colorScheme.primary)
            if (methods.size > 1) {
                Row(
                    horizontalArrangement = Arrangement.spacedBy(6.dp),
                    verticalAlignment = Alignment.CenterVertically,
                    modifier = Modifier.clip(RoundedCornerShape(10.dp)).clickable(onClick = onOpenPicker).padding(horizontal = 8.dp, vertical = 4.dp),
                ) {
                    Text("${safeIdx + 1}/${methods.size}", style = MaterialTheme.typography.labelLarge, color = MaterialTheme.colorScheme.onSurfaceVariant)
                    Icon(RustMathIcons.SwapHoriz, strings.chooseMethod, tint = MaterialTheme.colorScheme.primary, modifier = Modifier.size(18.dp))
                }
            }
        }
        Text(method.label, style = MaterialTheme.typography.headlineMedium, color = MaterialTheme.colorScheme.onBackground)
        if (methods.size > 1) {
            Row(horizontalArrangement = Arrangement.spacedBy(8.dp), modifier = Modifier.fillMaxWidth().horizontalScroll(rememberScrollState())) {
                methods.forEachIndexed { idx, option ->
                    FilterChip(selected = idx == safeIdx, onClick = { onSelectMethod(idx) }, label = { Text(option.label, maxLines = 1) })
                }
            }
        }
        Row(horizontalArrangement = Arrangement.spacedBy(8.dp), modifier = Modifier.fillMaxWidth().horizontalScroll(rememberScrollState())) {
            FilterChip(selected = !focusMode, onClick = { onModeChange(false) }, label = { Text(strings.allStepsMode) })
            FilterChip(selected = focusMode, onClick = { onModeChange(true) }, label = { Text(strings.stepByStepMode) })
            FilterChip(selected = detailLevel == StepDetailLevel.BRIEF, onClick = { onDetailChange(StepDetailLevel.BRIEF) }, label = { Text(strings.detailBriefLabel) })
            FilterChip(selected = detailLevel == StepDetailLevel.STANDARD, onClick = { onDetailChange(StepDetailLevel.STANDARD) }, label = { Text(strings.detailStandardLabel) })
            FilterChip(selected = detailLevel == StepDetailLevel.DETAILED, onClick = { onDetailChange(StepDetailLevel.DETAILED) }, label = { Text(strings.detailDetailedLabel) })
        }
    }
}
@OptIn(ExperimentalMaterial3Api::class)
@Composable
private fun MethodPicker(
    methods: List<MethodOption>,
    safeIdx: Int,
    strings: UiStrings,
    onSelect: (Int) -> Unit,
    onDismiss: () -> Unit,
) {
    ModalBottomSheet(onDismissRequest = onDismiss) {
        Column(verticalArrangement = Arrangement.spacedBy(8.dp), modifier = Modifier.fillMaxWidth().padding(horizontal = 20.dp, vertical = 8.dp)) {
            Text(strings.chooseMethod, style = MaterialTheme.typography.titleLarge)
            methods.forEachIndexed { idx, option ->
                val selected = idx == safeIdx
                Surface(
                    shape = RoundedCornerShape(14.dp),
                    color = if (selected) MaterialTheme.colorScheme.primaryContainer else MaterialTheme.colorScheme.surfaceContainerLow,
                    modifier = Modifier.fillMaxWidth().clickable { onSelect(idx) },
                ) {
                    Column(Modifier.padding(14.dp)) {
                        Text(option.label, style = MaterialTheme.typography.titleMedium, color = if (selected) MaterialTheme.colorScheme.onPrimaryContainer else MaterialTheme.colorScheme.onSurface)
                        Text(strings.verifiedStepsCount(option.steps.size), style = MaterialTheme.typography.labelMedium, color = MaterialTheme.colorScheme.onSurfaceVariant)
                    }
                }
            }
            Spacer(Modifier.height(20.dp))
        }
    }
}
