package org.rustmath.ui.screens

import androidx.compose.animation.AnimatedVisibility
import androidx.compose.animation.expandVertically
import androidx.compose.animation.fadeIn
import androidx.compose.animation.fadeOut
import androidx.compose.animation.shrinkVertically
import androidx.compose.foundation.background
import androidx.compose.foundation.clickable
import androidx.compose.foundation.horizontalScroll
import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.ExperimentalLayoutApi
import androidx.compose.foundation.layout.FlowRow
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
import androidx.compose.foundation.rememberScrollState
import androidx.compose.foundation.shape.CircleShape
import androidx.compose.foundation.shape.RoundedCornerShape
import androidx.compose.foundation.verticalScroll
import androidx.compose.material3.Button
import androidx.compose.material3.ButtonDefaults
import androidx.compose.material3.ExperimentalMaterial3Api
import androidx.compose.material3.FilterChip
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
import androidx.compose.runtime.remember
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.draw.alpha
import androidx.compose.ui.draw.clip
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.text.font.FontWeight
import androidx.compose.ui.unit.dp
import androidx.compose.ui.unit.sp
import org.rustmath.editor.engine.EditorCommand
import org.rustmath.editor.io.TextToAstParser
import org.rustmath.editor.model.IncompleteReason
import org.rustmath.editor.model.InputValidation
import org.rustmath.model.ErrorCodeDto
import org.rustmath.model.SolveResponse
import org.rustmath.model.extractCandidateVariables
import org.rustmath.state.RustMathController
import org.rustmath.ui.i18n.UiStrings
import org.rustmath.ui.icons.RustMathIcons
import org.rustmath.ui.keyboard.MathKeyboard
import org.rustmath.ui.math.MathFormulaView

@OptIn(ExperimentalMaterial3Api::class)
@Composable
fun InputScreen(
    controller: RustMathController,
    strings: UiStrings,
    onOpenExamples: () -> Unit,
    onOpenHistory: () -> Unit,
    onOpenSettings: () -> Unit,
    onPasteFromSystemClipboard: () -> Unit,
    modifier: Modifier = Modifier,
) {
    val editorState = controller.editorState
    val validation = controller.validation
    val liveSolve = controller.liveSolve
    val liveParse = controller.liveParse
    val hScroll = rememberScrollState()

    // Auto-scroll formula viewport when new tokens extend past the right edge
    LaunchedEffect(editorState.root.size, editorState.cursor) {
        if (editorState.cursor.path.isRoot && editorState.cursor.index == editorState.root.size) {
            hScroll.animateScrollTo(hScroll.maxValue)
        }
    }

    Scaffold(
        modifier = modifier.fillMaxSize(),
        containerColor = MaterialTheme.colorScheme.background,
        topBar = {
            TopAppBar(
                colors = TopAppBarDefaults.topAppBarColors(
                    containerColor = MaterialTheme.colorScheme.background,
                ),
                title = {
                    Row(
                        verticalAlignment = Alignment.CenterVertically,
                        horizontalArrangement = Arrangement.spacedBy(10.dp),
                    ) {
                        Icon(
                            imageVector = RustMathIcons.RustMathLogo,
                            contentDescription = strings.appName,
                            tint = Color.Unspecified,
                            modifier = Modifier.size(30.dp),
                        )
                        Text(
                            text = strings.appName,
                            style = MaterialTheme.typography.titleLarge,
                            color = MaterialTheme.colorScheme.onBackground,
                        )
                    }
                },
                actions = {
                    IconButton(onClick = onOpenExamples) {
                        Icon(RustMathIcons.Examples, contentDescription = strings.examplesTitle)
                    }
                    IconButton(onClick = { controller.keyboardVisible = !controller.keyboardVisible }) {
                        Icon(
                            RustMathIcons.KeyboardToggle,
                            contentDescription = "Toggle keyboard",
                            tint = if (controller.keyboardVisible) {
                                MaterialTheme.colorScheme.primary
                            } else {
                                MaterialTheme.colorScheme.onSurfaceVariant
                            },
                        )
                    }
                    IconButton(onClick = onOpenHistory) {
                        Icon(RustMathIcons.History, contentDescription = strings.historyTitle)
                    }
                    IconButton(onClick = onOpenSettings) {
                        Icon(RustMathIcons.Settings, contentDescription = strings.settingsTitle)
                    }
                },
            )
        },
        bottomBar = {
            AnimatedVisibility(
                visible = controller.keyboardVisible,
                enter = expandVertically() + fadeIn(),
                exit = shrinkVertically() + fadeOut(),
            ) {
                MathKeyboard(
                    activeTab = controller.activeTab,
                    capabilities = controller.capabilities,
                    strings = strings,
                    onSelectTab = { controller.activeTab = it },
                    onCommand = { controller.dispatch(it) },
                )
            }
        },
    ) { innerPadding ->
        Column(
            modifier = Modifier
                .fillMaxSize()
                .padding(innerPadding)
                .verticalScroll(rememberScrollState())
                .padding(horizontal = 16.dp),
        ) {
            // Problem kind label + quick paste button
            Row(
                verticalAlignment = Alignment.CenterVertically,
                horizontalArrangement = Arrangement.SpaceBetween,
                modifier = Modifier.fillMaxWidth(),
            ) {
                Text(
                    text = if (editorState.isEmpty) {
                        strings.problemPlaceholder
                    } else {
                        strings.nodeKindLabel(liveParse?.nodeKind)
                    },
                    style = MaterialTheme.typography.bodyMedium,
                    color = MaterialTheme.colorScheme.onSurfaceVariant,
                )
                if (editorState.isEmpty) {
                    Text(
                        text = strings.paste,
                        style = MaterialTheme.typography.labelLarge,
                        color = MaterialTheme.colorScheme.primary,
                        modifier = Modifier
                            .clip(RoundedCornerShape(8.dp))
                            .clickable(onClick = onPasteFromSystemClipboard)
                            .padding(horizontal = 8.dp, vertical = 4.dp),
                    )
                }
            }

            Spacer(Modifier.height(8.dp))

            // 2D Structural Formula Editor Canvas
            Row(
                verticalAlignment = Alignment.CenterVertically,
                modifier = Modifier
                    .fillMaxWidth()
                    .padding(vertical = 8.dp),
            ) {
                Box(
                    contentAlignment = Alignment.CenterStart,
                    modifier = Modifier
                        .weight(1f)
                        .horizontalScroll(hScroll)
                        .padding(vertical = 6.dp, horizontal = 4.dp),
                ) {
                    val adaptiveFontSize = when {
                        editorState.root.size > 16 -> 22.sp
                        editorState.root.size > 10 -> 26.sp
                        else -> 30.sp
                    }
                    MathFormulaView(
                        root = editorState.root,
                        baseFontSize = adaptiveFontSize,
                        textColor = MaterialTheme.colorScheme.onSurface,
                        editable = true,
                        selection = editorState.selection,
                        highlightEmptySlots = validation is InputValidation.Incomplete,
                        onTapSlot = { path, idx -> controller.dispatch(EditorCommand.TapSlot(path, idx)) },
                        onLongPressNode = { _, _ -> controller.dispatch(EditorCommand.ExpandSelection) },
                    )
                }

                if (!editorState.isEmpty) {
                    IconButton(
                        onClick = { controller.dispatch(EditorCommand.ClearAll) },
                        modifier = Modifier
                            .padding(start = 6.dp)
                            .size(34.dp)
                            .clip(CircleShape)
                            .background(MaterialTheme.colorScheme.surfaceContainerHighest),
                    ) {
                        Icon(
                            imageVector = RustMathIcons.Close,
                            contentDescription = "Clear",
                            tint = MaterialTheme.colorScheme.onSurfaceVariant,
                            modifier = Modifier.size(16.dp),
                        )
                    }
                }
            }

            Spacer(Modifier.height(8.dp))

            // Soft validation hint (never flashes red while typing incomplete slots)
            if (validation is InputValidation.Incomplete) {
                Surface(
                    shape = RoundedCornerShape(12.dp),
                    color = MaterialTheme.colorScheme.surfaceContainerLow,
                    modifier = Modifier
                        .fillMaxWidth()
                        .clickable { controller.jumpToFirstEmptySlot() },
                ) {
                    Text(
                        text = when (validation.reason) {
                            IncompleteReason.EMPTY_SLOT -> strings.fillEmptySlotHint
                            else -> strings.finishExpressionHint
                        },
                        style = MaterialTheme.typography.bodyMedium,
                        color = MaterialTheme.colorScheme.onSurfaceVariant,
                        modifier = Modifier.padding(horizontal = 14.dp, vertical = 10.dp),
                    )
                }
            }

            // Live Answer Preview / NeedsAssumption / Error card (stays softly dimmed when stale to prevent flicker)
            if (liveSolve != null) {
                LiveResultCard(
                    response = liveSolve,
                    selectedTargetVar = controller.selectedTargetVar,
                    isStale = controller.isLiveSolveStale,
                    strings = strings,
                    onSelectTargetVar = { controller.selectTargetVariable(it) },
                    modifier = Modifier.alpha(if (controller.isLiveSolveStale) 0.45f else 1f),
                )
            }

            // Primary CTA Button stays in layout while stale to avoid vertical jump; clicking flushes pending solve.
            if (liveSolve != null && liveSolve.ok) {
                Spacer(Modifier.height(20.dp))
                Box(
                    contentAlignment = Alignment.Center,
                    modifier = Modifier.fillMaxWidth(),
                ) {
                    Button(
                        onClick = { controller.openSteps() },
                        enabled = !controller.isLiveSolveStale || validation is InputValidation.Ready,
                        shape = RoundedCornerShape(28.dp),
                        contentPadding = PaddingValues(horizontal = 28.dp, vertical = 14.dp),
                        colors = ButtonDefaults.buttonColors(
                            containerColor = MaterialTheme.colorScheme.primary,
                            contentColor = MaterialTheme.colorScheme.onPrimary,
                        ),
                    ) {
                        Text(
                            text = strings.showSteps,
                            style = MaterialTheme.typography.titleMedium,
                            fontWeight = FontWeight.SemiBold,
                        )
                        Spacer(Modifier.width(8.dp))
                        Icon(
                            imageVector = RustMathIcons.ArrowForward,
                            contentDescription = null,
                            modifier = Modifier.size(18.dp),
                        )
                    }
                }
            }

            Spacer(Modifier.height(16.dp))
        }
    }
}

@OptIn(ExperimentalLayoutApi::class)
@Composable
private fun LiveResultCard(
    response: SolveResponse,
    selectedTargetVar: String?,
    isStale: Boolean,
    strings: UiStrings,
    onSelectTargetVar: (String) -> Unit,
    modifier: Modifier = Modifier,
) {
    val isOk = response.ok
    val accentColor = if (isOk) {
        MaterialTheme.colorScheme.primary
    } else if (response.error?.code == ErrorCodeDto.NEEDS_ASSUMPTION) {
        MaterialTheme.colorScheme.tertiary
    } else {
        MaterialTheme.colorScheme.error
    }

    Surface(
        shape = RoundedCornerShape(14.dp),
        color = MaterialTheme.colorScheme.surfaceContainerLow,
        modifier = modifier.fillMaxWidth(),
    ) {
        Row(modifier = Modifier.height(IntrinsicSize.Min)) {
            Box(
                modifier = Modifier
                    .width(4.dp)
                    .fillMaxHeight()
                    .background(accentColor),
            )
            Column(
                modifier = Modifier
                    .fillMaxWidth()
                    .padding(horizontal = 16.dp, vertical = 14.dp),
                verticalArrangement = Arrangement.spacedBy(8.dp),
            ) {
                if (isOk) {
                    Row(
                        verticalAlignment = Alignment.CenterVertically,
                        horizontalArrangement = Arrangement.SpaceBetween,
                        modifier = Modifier.fillMaxWidth(),
                    ) {
                        Text(
                            text = strings.answerLabel,
                            style = MaterialTheme.typography.labelLarge,
                            color = MaterialTheme.colorScheme.onSurfaceVariant,
                        )
                        if (response.verify.passed) {
                            VerificationBadge(
                                confidence = response.verify.overallConfidence,
                                strings = strings,
                            )
                        }
                    }

                    val answerAst = remember(response.answer) { TextToAstParser.parseForDisplay(response.answer) }
                    Box(modifier = Modifier.horizontalScroll(rememberScrollState())) {
                        if (answerAst.size > 0 && !response.answer.contains("если ") && !response.answer.contains("if ")) {
                            MathFormulaView(
                                root = answerAst,
                                baseFontSize = 22.sp,
                                textColor = MaterialTheme.colorScheme.onSurface,
                                editable = false,
                            )
                        } else {
                            Text(
                                text = response.answer,
                                style = MaterialTheme.typography.titleMedium,
                                color = MaterialTheme.colorScheme.onSurface,
                            )
                        }
                    }

                    if (response.alternativeForms.isNotEmpty()) {
                        Text(
                            text = "${strings.alternateForms}: ${response.alternativeForms.joinToString("  ·  ")}",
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

                    if (response.alternatives.isNotEmpty()) {
                        Text(
                            text = strings.methodsAvailable(1 + response.alternatives.size),
                            style = MaterialTheme.typography.labelMedium,
                            color = MaterialTheme.colorScheme.primary,
                        )
                    }
                } else {
                    val err = response.error
                    val candidates = remember(err) { err?.extractCandidateVariables().orEmpty() }
                    Text(
                        text = err?.message.orEmpty(),
                        style = MaterialTheme.typography.bodyLarge,
                        color = MaterialTheme.colorScheme.onSurface,
                    )
                    if (candidates.isNotEmpty()) {
                        Text(
                            text = strings.solveForVar,
                            style = MaterialTheme.typography.labelLarge,
                            color = MaterialTheme.colorScheme.onSurfaceVariant,
                        )
                        FlowRow(horizontalArrangement = Arrangement.spacedBy(8.dp)) {
                            candidates.forEach { variable ->
                                FilterChip(
                                    selected = selectedTargetVar == variable,
                                    enabled = !isStale,
                                    onClick = { onSelectTargetVar(variable) },
                                    label = { Text(variable, fontWeight = FontWeight.SemiBold) },
                                )
                            }
                        }
                    }
                }
            }
        }
    }
}

@Composable
fun VerificationBadge(
    confidence: String,
    strings: UiStrings,
) {
    val isProved = confidence == "proved"
    val container = if (isProved) {
        MaterialTheme.colorScheme.tertiaryContainer
    } else {
        MaterialTheme.colorScheme.secondaryContainer
    }
    val content = if (isProved) {
        MaterialTheme.colorScheme.onTertiaryContainer
    } else {
        MaterialTheme.colorScheme.onSecondaryContainer
    }

    Row(
        verticalAlignment = Alignment.CenterVertically,
        horizontalArrangement = Arrangement.spacedBy(4.dp),
        modifier = Modifier
            .clip(RoundedCornerShape(999.dp))
            .background(container)
            .padding(horizontal = 8.dp, vertical = 3.dp),
    ) {
        Icon(
            imageVector = RustMathIcons.Verified,
            contentDescription = null,
            tint = content,
            modifier = Modifier.size(14.dp),
        )
        Text(
            text = if (isProved) strings.verifiedProved else strings.verifiedNumeric,
            style = MaterialTheme.typography.labelMedium,
            color = content,
        )
    }
}
