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
import androidx.compose.material3.Button
import androidx.compose.material3.CardDefaults
import androidx.compose.material3.ElevatedCard
import androidx.compose.material3.ExperimentalMaterial3Api
import androidx.compose.material3.FilterChip
import androidx.compose.material3.Icon
import androidx.compose.material3.IconButton
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.ModalBottomSheet
import androidx.compose.material3.OutlinedButton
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
import androidx.compose.ui.text.font.FontWeight
import androidx.compose.ui.unit.dp
import androidx.compose.ui.unit.sp
import org.rustmath.editor.io.TextToAstParser
import org.rustmath.model.SolveResponse
import org.rustmath.model.StepCardDto
import org.rustmath.ui.i18n.UiStrings
import org.rustmath.ui.icons.RustMathIcons
import org.rustmath.ui.math.MathFormulaView

private data class MethodOption(
    val methodId: String,
    val label: String,
    val answer: String,
    val alternativeForms: List<String>,
    val steps: List<StepCardDto>,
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
) {
    val methods = remember(response) {
        buildList {
            add(
                MethodOption(
                    methodId = response.methodId,
                    label = response.methodLabel.ifBlank { response.methodId },
                    answer = response.answer,
                    alternativeForms = response.alternativeForms,
                    steps = response.steps,
                ),
            )
            response.alternatives.forEach { alt ->
                add(
                    MethodOption(
                        methodId = alt.methodId,
                        label = alt.methodLabel.ifBlank { alt.methodId },
                        answer = alt.answer,
                        alternativeForms = alt.alternativeForms,
                        steps = alt.steps,
                    ),
                )
            }
        }
    }

    val safeMethodIdx = selectedMethodIndex.coerceIn(0, methods.lastIndex.coerceAtLeast(0))
    val activeMethod = methods[safeMethodIdx]

    var stepByStepMode by remember { mutableStateOf(false) }
    var focusedStepIdx by remember(safeMethodIdx) { mutableStateOf(0) }
    var showMethodPicker by remember { mutableStateOf(false) }
    var whyStep by remember { mutableStateOf<StepCardDto?>(null) }

    Scaffold(
        modifier = modifier.fillMaxSize(),
        containerColor = MaterialTheme.colorScheme.background,
        topBar = {
            TopAppBar(
                colors = TopAppBarDefaults.topAppBarColors(
                    containerColor = MaterialTheme.colorScheme.background,
                ),
                navigationIcon = {
                    IconButton(onClick = onBack) {
                        Icon(RustMathIcons.ArrowBack, contentDescription = "Back")
                    }
                },
                title = {
                    Text(
                        text = strings.stepsTitle,
                        style = MaterialTheme.typography.titleLarge,
                    )
                },
                actions = {
                    IconButton(
                        onClick = {
                            val summary = buildString {
                                appendLine(response.problem)
                                appendLine("${strings.answerLabel}: ${activeMethod.answer}")
                                if (activeMethod.alternativeForms.isNotEmpty()) {
                                    appendLine("${strings.alternateForms}: ${activeMethod.alternativeForms.joinToString(" · ")}")
                                }
                                activeMethod.steps.forEach { s ->
                                    appendLine("${s.index + 1}. ${s.text}: ${s.before} -> ${s.after}")
                                }
                            }
                            onCopySolution(summary.trim())
                        },
                    ) {
                        Icon(RustMathIcons.Copy, contentDescription = strings.copy)
                    }
                },
            )
        },
        bottomBar = {
            if (stepByStepMode && activeMethod.steps.isNotEmpty()) {
                Surface(
                    tonalElevation = 3.dp,
                    color = MaterialTheme.colorScheme.surface,
                ) {
                    Row(
                        verticalAlignment = Alignment.CenterVertically,
                        horizontalArrangement = Arrangement.SpaceBetween,
                        modifier = Modifier
                            .fillMaxWidth()
                            .padding(horizontal = 16.dp, vertical = 12.dp),
                    ) {
                        OutlinedButton(
                            onClick = { if (focusedStepIdx > 0) focusedStepIdx-- },
                            enabled = focusedStepIdx > 0,
                            shape = RoundedCornerShape(24.dp),
                        ) {
                            Icon(RustMathIcons.ArrowBack, contentDescription = null, modifier = Modifier.size(18.dp))
                        }

                        Text(
                            text = strings.stepOf(focusedStepIdx + 1, activeMethod.steps.size),
                            style = MaterialTheme.typography.labelLarge,
                            color = MaterialTheme.colorScheme.onSurfaceVariant,
                        )

                        Button(
                            onClick = {
                                if (focusedStepIdx < activeMethod.steps.lastIndex) {
                                    focusedStepIdx++
                                } else {
                                    stepByStepMode = false
                                }
                            },
                            shape = RoundedCornerShape(24.dp),
                        ) {
                            Text(strings.nextStep)
                            Spacer(Modifier.width(6.dp))
                            Icon(RustMathIcons.ArrowForward, contentDescription = null, modifier = Modifier.size(18.dp))
                        }
                    }
                }
            }
        },
    ) { innerPadding ->
        LazyColumn(
            contentPadding = PaddingValues(horizontal = 16.dp, vertical = 8.dp),
            verticalArrangement = Arrangement.spacedBy(12.dp),
            modifier = Modifier
                .fillMaxSize()
                .padding(innerPadding),
        ) {
            // Summary Answer Card
            item {
                Surface(
                    shape = RoundedCornerShape(14.dp),
                    color = MaterialTheme.colorScheme.surfaceContainerLow,
                    modifier = Modifier.fillMaxWidth(),
                ) {
                    Row(modifier = Modifier.height(IntrinsicSize.Min)) {
                        Box(
                            modifier = Modifier
                                .width(4.dp)
                                .fillMaxHeight()
                                .background(MaterialTheme.colorScheme.primary),
                        )
                        Column(
                            verticalArrangement = Arrangement.spacedBy(6.dp),
                            modifier = Modifier
                                .fillMaxWidth()
                                .padding(16.dp),
                        ) {
                            Row(
                                verticalAlignment = Alignment.CenterVertically,
                                horizontalArrangement = Arrangement.SpaceBetween,
                                modifier = Modifier.fillMaxWidth(),
                            ) {
                                Text(
                                    text = strings.answerLabel,
                                    style = MaterialTheme.typography.labelLarge,
                                    color = MaterialTheme.colorScheme.primary,
                                )
                                VerificationBadge(
                                    confidence = response.verify.overallConfidence,
                                    strings = strings,
                                )
                            }

                            val ansAst = remember(activeMethod.answer) { TextToAstParser.parseForDisplay(activeMethod.answer) }
                            Box(modifier = Modifier.horizontalScroll(rememberScrollState())) {
                                if (ansAst.size > 0 && !activeMethod.answer.contains("если ") && !activeMethod.answer.contains("if ")) {
                                    MathFormulaView(
                                        root = ansAst,
                                        baseFontSize = 24.sp,
                                        textColor = MaterialTheme.colorScheme.onSurface,
                                    )
                                } else {
                                    Text(
                                        text = activeMethod.answer,
                                        style = MaterialTheme.typography.titleMedium,
                                        color = MaterialTheme.colorScheme.onSurface,
                                    )
                                }
                            }

                            if (activeMethod.alternativeForms.isNotEmpty()) {
                                Text(
                                    text = "${strings.alternateForms}: ${activeMethod.alternativeForms.joinToString("  ·  ")}",
                                    style = MaterialTheme.typography.bodyMedium,
                                    color = MaterialTheme.colorScheme.onSurfaceVariant,
                                )
                            }

                            if (response.domain.isNotBlank()) {
                                Text(
                                    text = "${strings.domainLabel}: ${response.domain}",
                                    style = MaterialTheme.typography.bodyMedium,
                                    color = MaterialTheme.colorScheme.onSurfaceVariant,
                                )
                            }
                            Text(
                                text = strings.verifiedStepsCount(response.verify.stepCount),
                                style = MaterialTheme.typography.labelMedium,
                                color = MaterialTheme.colorScheme.onSurfaceVariant,
                            )
                        }
                    }
                }
            }

            // Method Switcher & View Mode Controls
            item {
                Column(verticalArrangement = Arrangement.spacedBy(8.dp)) {
                    Row(
                        verticalAlignment = Alignment.CenterVertically,
                        horizontalArrangement = Arrangement.SpaceBetween,
                        modifier = Modifier.fillMaxWidth(),
                    ) {
                        Text(
                            text = strings.chooseMethod,
                            style = MaterialTheme.typography.labelLarge,
                            color = MaterialTheme.colorScheme.primary,
                        )
                        if (methods.size > 1) {
                            Row(
                                verticalAlignment = Alignment.CenterVertically,
                                horizontalArrangement = Arrangement.spacedBy(6.dp),
                                modifier = Modifier
                                    .clip(RoundedCornerShape(10.dp))
                                    .clickable { showMethodPicker = true }
                                    .padding(horizontal = 8.dp, vertical = 4.dp),
                            ) {
                                Text(
                                    text = "${safeMethodIdx + 1}/${methods.size}",
                                    style = MaterialTheme.typography.labelLarge,
                                    color = MaterialTheme.colorScheme.onSurfaceVariant,
                                )
                                Icon(
                                    imageVector = RustMathIcons.SwapHoriz,
                                    contentDescription = strings.chooseMethod,
                                    tint = MaterialTheme.colorScheme.primary,
                                    modifier = Modifier.size(18.dp),
                                )
                            }
                        }
                    }

                    Text(
                        text = activeMethod.label,
                        style = MaterialTheme.typography.headlineMedium,
                        color = MaterialTheme.colorScheme.onBackground,
                    )

                    if (methods.size > 1) {
                        Row(
                            horizontalArrangement = Arrangement.spacedBy(8.dp),
                            modifier = Modifier
                                .fillMaxWidth()
                                .horizontalScroll(rememberScrollState()),
                        ) {
                            methods.forEachIndexed { idx, opt ->
                                FilterChip(
                                    selected = idx == safeMethodIdx,
                                    onClick = { onSelectMethod(idx) },
                                    label = { Text(opt.label, maxLines = 1) },
                                )
                            }
                        }
                    }

                    Row(horizontalArrangement = Arrangement.spacedBy(8.dp)) {
                        FilterChip(
                            selected = !stepByStepMode,
                            onClick = { stepByStepMode = false },
                            label = { Text(strings.allStepsMode) },
                        )
                        FilterChip(
                            selected = stepByStepMode,
                            onClick = {
                                focusedStepIdx = 0
                                stepByStepMode = true
                            },
                            label = { Text(strings.stepByStepMode) },
                        )
                    }
                }
            }

            // Step Cards
            val visibleSteps = if (stepByStepMode && activeMethod.steps.isNotEmpty()) {
                listOf(activeMethod.steps[focusedStepIdx.coerceIn(0, activeMethod.steps.lastIndex)])
            } else {
                activeMethod.steps
            }

            items(visibleSteps, key = { "${activeMethod.methodId}_${it.index}" }) { step ->
                StepCardView(
                    step = step,
                    strings = strings,
                    onOpenWhy = { whyStep = step },
                )
            }

            item { Spacer(Modifier.height(16.dp)) }
        }
    }

    if (showMethodPicker) {
        ModalBottomSheet(onDismissRequest = { showMethodPicker = false }) {
            Column(
                verticalArrangement = Arrangement.spacedBy(8.dp),
                modifier = Modifier
                    .fillMaxWidth()
                    .padding(horizontal = 20.dp, vertical = 8.dp),
            ) {
                Text(
                    text = strings.chooseMethod,
                    style = MaterialTheme.typography.titleLarge,
                )
                methods.forEachIndexed { idx, opt ->
                    val selected = idx == safeMethodIdx
                    Surface(
                        shape = RoundedCornerShape(14.dp),
                        color = if (selected) {
                            MaterialTheme.colorScheme.primaryContainer
                        } else {
                            MaterialTheme.colorScheme.surfaceContainerLow
                        },
                        modifier = Modifier
                            .fillMaxWidth()
                            .clickable {
                                onSelectMethod(idx)
                                showMethodPicker = false
                            },
                    ) {
                        Column(modifier = Modifier.padding(14.dp)) {
                            Text(
                                text = opt.label,
                                style = MaterialTheme.typography.titleMedium,
                                color = if (selected) {
                                    MaterialTheme.colorScheme.onPrimaryContainer
                                } else {
                                    MaterialTheme.colorScheme.onSurface
                                },
                            )
                            Text(
                                text = strings.verifiedStepsCount(opt.steps.size),
                                style = MaterialTheme.typography.labelMedium,
                                color = MaterialTheme.colorScheme.onSurfaceVariant,
                            )
                        }
                    }
                }
                Spacer(Modifier.height(20.dp))
            }
        }
    }

    val selectedWhy = whyStep
    if (selectedWhy != null) {
        ModalBottomSheet(onDismissRequest = { whyStep = null }) {
            Column(
                verticalArrangement = Arrangement.spacedBy(12.dp),
                modifier = Modifier
                    .fillMaxWidth()
                    .padding(horizontal = 20.dp, vertical = 8.dp),
            ) {
                Text(text = strings.whyTitle, style = MaterialTheme.typography.titleLarge)
                Text(
                    text = selectedWhy.text,
                    style = MaterialTheme.typography.bodyLarge,
                    color = MaterialTheme.colorScheme.onSurface,
                )
                Surface(
                    shape = RoundedCornerShape(14.dp),
                    color = MaterialTheme.colorScheme.primaryContainer.copy(alpha = 0.45f),
                    modifier = Modifier.fillMaxWidth(),
                ) {
                    Column(
                        verticalArrangement = Arrangement.spacedBy(8.dp),
                        modifier = Modifier.padding(14.dp),
                    ) {
                        val beforeAst = remember(selectedWhy.before) { TextToAstParser.parseForDisplay(selectedWhy.before) }
                        val afterAst = remember(selectedWhy.after) { TextToAstParser.parseForDisplay(selectedWhy.after) }
                        Box(modifier = Modifier.horizontalScroll(rememberScrollState())) {
                            MathFormulaView(root = beforeAst, baseFontSize = 20.sp)
                        }
                        Text("↓", color = MaterialTheme.colorScheme.primary, fontWeight = FontWeight.Bold)
                        Box(modifier = Modifier.horizontalScroll(rememberScrollState())) {
                            MathFormulaView(
                                root = afterAst,
                                baseFontSize = 20.sp,
                                textColor = MaterialTheme.colorScheme.primary,
                            )
                        }
                    }
                }
                Row(
                    verticalAlignment = Alignment.CenterVertically,
                    horizontalArrangement = Arrangement.SpaceBetween,
                    modifier = Modifier.fillMaxWidth(),
                ) {
                    Text(
                        text = "${strings.ruleLabel}: ${selectedWhy.ruleId}",
                        style = MaterialTheme.typography.labelMedium,
                        color = MaterialTheme.colorScheme.onSurfaceVariant,
                    )
                    if (selectedWhy.verified) {
                        VerificationBadge(confidence = selectedWhy.confidence, strings = strings)
                    }
                }
                Spacer(Modifier.height(24.dp))
            }
        }
    }
}

@Composable
private fun StepCardView(
    step: StepCardDto,
    strings: UiStrings,
    onOpenWhy: () -> Unit,
) {
    ElevatedCard(
        shape = RoundedCornerShape(18.dp),
        colors = CardDefaults.elevatedCardColors(
            containerColor = MaterialTheme.colorScheme.surfaceContainerLowest,
        ),
        elevation = CardDefaults.elevatedCardElevation(defaultElevation = 2.dp),
        modifier = Modifier.fillMaxWidth(),
    ) {
        Column(
            verticalArrangement = Arrangement.spacedBy(10.dp),
            modifier = Modifier.padding(16.dp),
        ) {
            Row(
                verticalAlignment = Alignment.CenterVertically,
                horizontalArrangement = Arrangement.SpaceBetween,
                modifier = Modifier.fillMaxWidth(),
            ) {
                Text(
                    text = "${step.index + 1}. ${step.text}",
                    style = MaterialTheme.typography.titleMedium,
                    color = MaterialTheme.colorScheme.primary,
                    modifier = Modifier.weight(1f),
                )
            }

            val beforeAst = remember(step.before) { TextToAstParser.parseForDisplay(step.before) }
            val afterAst = remember(step.after) { TextToAstParser.parseForDisplay(step.after) }

            Box(modifier = Modifier.horizontalScroll(rememberScrollState())) {
                MathFormulaView(
                    root = beforeAst,
                    baseFontSize = 20.sp,
                    textColor = MaterialTheme.colorScheme.onSurfaceVariant,
                )
            }

            Row(
                verticalAlignment = Alignment.CenterVertically,
                horizontalArrangement = Arrangement.spacedBy(10.dp),
                modifier = Modifier.fillMaxWidth(),
            ) {
                Text(
                    text = "↓",
                    fontSize = 18.sp,
                    color = MaterialTheme.colorScheme.primary,
                    fontWeight = FontWeight.Bold,
                )
                Box(modifier = Modifier.horizontalScroll(rememberScrollState())) {
                    MathFormulaView(
                        root = afterAst,
                        baseFontSize = 22.sp,
                        textColor = MaterialTheme.colorScheme.onSurface,
                    )
                }
            }

            OutlinedButton(
                onClick = onOpenWhy,
                shape = RoundedCornerShape(20.dp),
                contentPadding = PaddingValues(horizontal = 14.dp, vertical = 6.dp),
            ) {
                Icon(
                    imageVector = RustMathIcons.Lightbulb,
                    contentDescription = null,
                    tint = MaterialTheme.colorScheme.primary,
                    modifier = Modifier.size(16.dp),
                )
                Spacer(Modifier.width(6.dp))
                Text(
                    text = strings.whyButton,
                    style = MaterialTheme.typography.labelLarge,
                    color = MaterialTheme.colorScheme.primary,
                )
            }
        }
    }
}
