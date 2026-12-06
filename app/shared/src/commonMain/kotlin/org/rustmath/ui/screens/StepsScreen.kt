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
import androidx.compose.material3.ExperimentalMaterial3Api
import androidx.compose.material3.FilterChip
import androidx.compose.material3.Icon
import androidx.compose.material3.IconButton
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.ModalBottomSheet
import androidx.compose.material3.Scaffold
import androidx.compose.material3.Surface
import androidx.compose.material3.Text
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
import org.rustmath.editor.io.TextToAstParser
import org.rustmath.model.ConditionalBranchDto
import org.rustmath.model.PropertySectionDto
import org.rustmath.model.SolveResponse
import org.rustmath.model.StepCardDto
import org.rustmath.model.TextSpanDto
import org.rustmath.ui.i18n.UiStrings
import org.rustmath.ui.icons.RustMathIcons
import org.rustmath.ui.math.MathFormulaView
import org.rustmath.ui.math.TextSpansView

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
) {
    val methods = remember(response) { buildMethods(response) }
    val safeIdx = selectedMethodIndex.coerceIn(0, methods.lastIndex.coerceAtLeast(0))
    val method = methods[safeIdx]
    var focusMode by remember { mutableStateOf(false) }
    var focused by remember(safeIdx) { mutableStateOf(0) }
    var showPicker by remember { mutableStateOf(false) }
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
                    IconButton(onClick = { onCopySolution(copySummary(response, method, strings)) }) {
                        Icon(RustMathIcons.Copy, contentDescription = strings.copy)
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
            item {
                MethodHeader(
                    methods = methods,
                    method = method,
                    safeIdx = safeIdx,
                    focusMode = focusMode,
                    strings = strings,
                    onSelectMethod = onSelectMethod,
                    onOpenPicker = { showPicker = true },
                    onModeChange = { focusMode = it; if (it) focused = 0 },
                )
            }
            if (method.structuredSections.isNotEmpty()) item { SectionList(method.structuredSections) }
            if (method.branches.isNotEmpty()) item { BranchList(method.branches, strings) }

            val visible = if (focusMode && method.steps.isNotEmpty()) {
                listOf(method.steps[focused.coerceIn(0, method.steps.lastIndex)])
            } else {
                method.steps
            }
            items(visible, key = { "${method.methodId}_${it.index}" }) { step ->
                StepCardView(step, strings, expandAllSubstepsByDefault, showBefore = focusMode, onOpenWhy = { whyStep = it })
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

private fun copySummary(response: SolveResponse, method: MethodOption, strings: UiStrings): String = buildString {
    appendLine(response.problem)
    appendLine("${strings.answerLabel}: ${method.answer}")
    if (method.alternativeForms.isNotEmpty()) appendLine("${strings.alternateForms}: ${method.alternativeForms.joinToString(" · ")}")
    method.steps.forEach { appendLine("${it.index + 1}. ${it.text}: ${it.before} -> ${it.after}") }
}.trim()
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
        return
    }
    val ast = remember(method.answer) { TextToAstParser.parseForDisplay(method.answer) }
    Box(Modifier.horizontalScroll(rememberScrollState())) {
        if (ast.size > 0 && !isNaturalProseAnswer(method.answer)) {
            MathFormulaView(root = ast, baseFontSize = 24.sp, textColor = MaterialTheme.colorScheme.onSurface)
        } else {
            Text(method.answer, style = MaterialTheme.typography.titleMedium, color = MaterialTheme.colorScheme.onSurface)
        }
    }
}
@Composable
private fun MethodHeader(
    methods: List<MethodOption>,
    method: MethodOption,
    safeIdx: Int,
    focusMode: Boolean,
    strings: UiStrings,
    onSelectMethod: (Int) -> Unit,
    onOpenPicker: () -> Unit,
    onModeChange: (Boolean) -> Unit,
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
        Row(horizontalArrangement = Arrangement.spacedBy(8.dp)) {
            FilterChip(selected = !focusMode, onClick = { onModeChange(false) }, label = { Text(strings.allStepsMode) })
            FilterChip(selected = focusMode, onClick = { onModeChange(true) }, label = { Text(strings.stepByStepMode) })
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
@Composable
private fun SectionList(sections: List<PropertySectionDto>) {
    Column(verticalArrangement = Arrangement.spacedBy(10.dp)) {
        sections.forEach { section ->
            Surface(shape = RoundedCornerShape(14.dp), color = MaterialTheme.colorScheme.surfaceContainerLow, modifier = Modifier.fillMaxWidth()) {
                Column(verticalArrangement = Arrangement.spacedBy(6.dp), modifier = Modifier.padding(14.dp)) {
                    if (section.title.isNotBlank()) Text(section.title, style = MaterialTheme.typography.labelLarge, color = MaterialTheme.colorScheme.primary)
                    section.rows.forEach { row ->
                        Row(horizontalArrangement = Arrangement.spacedBy(6.dp), modifier = Modifier.fillMaxWidth()) {
                            Text("${row.label}:", style = MaterialTheme.typography.labelMedium, color = MaterialTheme.colorScheme.onSurfaceVariant)
                            TextSpansView(row.valueSpans, MaterialTheme.typography.bodyMedium, 16.sp, MaterialTheme.colorScheme.onSurface, Modifier.weight(1f))
                        }
                    }
                }
            }
        }
    }
}

@Composable
private fun BranchList(branches: List<ConditionalBranchDto>, strings: UiStrings) {
    Column(verticalArrangement = Arrangement.spacedBy(8.dp)) {
        branches.forEach { branch ->
            Surface(shape = RoundedCornerShape(14.dp), color = MaterialTheme.colorScheme.surfaceContainerLow, modifier = Modifier.fillMaxWidth()) {
                Column(verticalArrangement = Arrangement.spacedBy(6.dp), modifier = Modifier.padding(14.dp)) {
                    if (branch.conditionSpans.isNotEmpty()) {
                        TextSpansView(branch.conditionSpans, MaterialTheme.typography.labelLarge, 16.sp, MaterialTheme.colorScheme.primary)
                    }
                    if (branch.answerSpans.isNotEmpty()) {
                        TextSpansView(branch.answerSpans, MaterialTheme.typography.bodyLarge, 18.sp, MaterialTheme.colorScheme.onSurface)
                    }
                    if (branch.domain.isNotBlank()) {
                        Text("${strings.domainLabel}: ${branch.domain}", style = MaterialTheme.typography.bodySmall, color = MaterialTheme.colorScheme.onSurfaceVariant)
                    }
                    if (branch.confidenceLabel.isNotBlank()) {
                        Text(branch.confidenceLabel, style = MaterialTheme.typography.labelMedium, color = MaterialTheme.colorScheme.primary)
                    }
                }
            }
        }
    }
}
