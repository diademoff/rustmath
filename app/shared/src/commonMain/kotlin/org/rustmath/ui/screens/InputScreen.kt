package org.rustmath.ui.screens

import androidx.compose.animation.AnimatedVisibility
import androidx.compose.animation.core.VisibilityThreshold
import androidx.compose.animation.expandVertically
import androidx.compose.animation.fadeIn
import androidx.compose.animation.fadeOut
import androidx.compose.animation.shrinkVertically
import androidx.compose.foundation.border
import androidx.compose.foundation.clickable
import androidx.compose.foundation.focusable
import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.Row
import androidx.compose.foundation.layout.Spacer
import androidx.compose.foundation.layout.fillMaxSize
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.height
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.size
import androidx.compose.foundation.layout.width
import androidx.compose.foundation.rememberScrollState
import androidx.compose.foundation.shape.RoundedCornerShape
import androidx.compose.foundation.verticalScroll
import androidx.compose.material3.ExperimentalMaterial3Api
import androidx.compose.material3.Icon
import androidx.compose.material3.IconButton
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Scaffold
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
import androidx.compose.ui.draw.clip
import androidx.compose.ui.focus.FocusRequester
import androidx.compose.ui.focus.focusRequester
import androidx.compose.ui.focus.onFocusChanged
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.graphics.graphicsLayer
import androidx.compose.ui.input.key.onPreviewKeyEvent
import androidx.compose.ui.platform.LocalClipboardManager
import androidx.compose.ui.semantics.semantics
import androidx.compose.ui.unit.IntSize
import androidx.compose.ui.unit.dp
import org.rustmath.editor.engine.EditorCommand
import org.rustmath.editor.model.InputValidation
import org.rustmath.state.ActiveScreen
import org.rustmath.state.RustMathController
import org.rustmath.ui.handleHardwareKeyEvent
import org.rustmath.ui.i18n.UiStrings
import org.rustmath.ui.icons.RustMathIcons
import org.rustmath.ui.keyboard.MathKeyboard
import org.rustmath.ui.math.FormulaViewport
import org.rustmath.ui.motion.FluidMotion
import org.rustmath.ui.motion.LocalMotionScale
import org.rustmath.ui.motion.lazyAnimateFloatAsState
import org.rustmath.ui.motion.rememberFluidHaptics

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
    Scaffold(
        modifier = modifier.fillMaxSize(),
        containerColor = MaterialTheme.colorScheme.background,
        topBar = {
            InputTopBar(
                strings = strings,
                keyboardVisible = controller.keyboardVisible && !controller.keyboardCollapsedByHardware,
                showFallbackClear = !controller.keyboardVisible && !controller.editorState.isEmpty,
                onClearAll = { controller.dispatch(EditorCommand.ClearAll) },
                onToggleKeyboard = { controller.toggleOnScreenKeyboard() },
                onOpenExamples = onOpenExamples,
                onOpenHistory = onOpenHistory,
                onOpenSettings = onOpenSettings,
            )
        },
        bottomBar = { InputKeyboard(controller, strings) },
    ) { innerPadding ->
        InputContentBody(
            controller = controller,
            strings = strings,
            onPasteFromSystemClipboard = onPasteFromSystemClipboard,
            modifier = Modifier
                .fillMaxSize()
                .padding(innerPadding)
                .verticalScroll(rememberScrollState())
                .padding(horizontal = 16.dp),
        )
    }
}

@Composable
private fun InputKeyboard(controller: RustMathController, strings: UiStrings) {
    val motionScale = LocalMotionScale.current
    AnimatedVisibility(
        visible = controller.keyboardVisible,
        enter = expandVertically(FluidMotion.Sheet.spec(motionScale, IntSize.VisibilityThreshold)) +
            fadeIn(FluidMotion.NavFade.float(motionScale)),
        exit = shrinkVertically(FluidMotion.Sheet.spec(motionScale, IntSize.VisibilityThreshold)) +
            fadeOut(FluidMotion.NavFade.float(motionScale)),
    ) {
        MathKeyboard(
            activeTab = controller.activeTab,
            locale = controller.locale,
            validation = controller.validation,
            capabilities = controller.capabilities,
            isFormulaEmpty = controller.editorState.isEmpty,
            strings = strings,
            onSelectTab = { controller.activeTab = it },
            onCommand = { controller.dispatch(it) },
            onJumpEmptySlot = { controller.jumpToFirstEmptySlot() },
            onEnterAction = { controller.onEnterPressed() },
            gridCollapsed = controller.keyboardCollapsedByHardware,
            onExpandGrid = { controller.keyboardCollapsedByHardware = false },
            errorStatusText = controller.enterErrorStatus,
            enterShakeTick = controller.enterShakeTick,
        )
    }
}

@Composable
private fun InputContentBody(
    controller: RustMathController,
    strings: UiStrings,
    onPasteFromSystemClipboard: () -> Unit,
    modifier: Modifier = Modifier,
) {
    val editorState = controller.editorState
    val validation = controller.validation
    val liveSolve = controller.liveSolve
    val haptics = rememberFluidHaptics()
    val staleAlpha = lazyAnimateFloatAsState(if (controller.isLiveSolveStale) 0.45f else 1f, FluidMotion.Snappy)

    Column(modifier = modifier) {
        InputStatusHeader(
            isEmpty = editorState.isEmpty,
            nodeKind = controller.liveParse?.nodeKind,
            strings = strings,
            onPasteFromSystemClipboard = onPasteFromSystemClipboard,
        )
        Spacer(Modifier.height(8.dp))
        InputFormulaRow(controller = controller, strings = strings)
        Spacer(Modifier.height(8.dp))

        if (validation is InputValidation.Incomplete && !controller.keyboardVisible) {
            IncompleteHintBanner(validation.reason, strings) { haptics.tick(); controller.jumpToFirstEmptySlot() }
        }
        if (liveSolve != null) {
            LiveResultCard(
                response = liveSolve,
                selectedTargetVar = controller.selectedTargetVar,
                isStale = controller.isLiveSolveStale,
                strings = strings,
                onSelectTargetVar = { controller.selectTargetVariable(it) },
                onApplyActionHint = { controller.applyActionHint(it) },
                modifier = Modifier.graphicsLayer { alpha = staleAlpha.value.coerceIn(0f, 1f) },
            )
        }
        if (liveSolve != null && liveSolve.ok) {
            Spacer(Modifier.height(20.dp))
            ShowStepsButton(
                label = strings.showSteps,
                enabled = !controller.isOpeningSteps &&
                    (!controller.isLiveSolveStale || validation is InputValidation.Ready),
                onClick = { haptics.confirm(); controller.openSteps() },
            )
        }
        Spacer(Modifier.height(16.dp))
    }
}

@Composable
private fun InputStatusHeader(
    isEmpty: Boolean,
    nodeKind: String?,
    strings: UiStrings,
    onPasteFromSystemClipboard: () -> Unit,
) {
    Row(
        verticalAlignment = Alignment.CenterVertically,
        horizontalArrangement = Arrangement.SpaceBetween,
        modifier = Modifier.fillMaxWidth(),
    ) {
        Text(
            text = if (isEmpty) strings.problemPlaceholder else strings.nodeKindLabel(nodeKind),
            style = MaterialTheme.typography.bodyMedium,
            color = MaterialTheme.colorScheme.onSurfaceVariant,
        )
        if (isEmpty) {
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
}

@Composable
private fun InputFormulaRow(
    controller: RustMathController,
    strings: UiStrings,
) {
    val editorState = controller.editorState
    val focus = remember { FocusRequester() }
    val clipboard = LocalClipboardManager.current
    var focused by remember { mutableStateOf(false) }
    val active = controller.activeScreen == ActiveScreen.INPUT && controller.panel == null
    LaunchedEffect(active) {
        if (active) focus.requestFocus()
    }
    FormulaViewport(
        root = editorState.root,
        cursor = editorState.cursor,
        selection = editorState.selection,
        highlightEmptySlots = controller.validation is InputValidation.Incomplete,
        locale = controller.locale,
        capabilities = controller.capabilities,
        strings = strings,
        editorContentDescription = strings.formulaEditorLabel,
        addRowLabel = strings.addRowLabel,
        addColumnLabel = strings.addColumnLabel,
        onTapSlot = { path, idx ->
            focus.requestFocus()
            controller.dispatch(EditorCommand.TapSlot(path, idx))
        },
        onDoubleTapSlot = { _, _ -> controller.dispatch(EditorCommand.ExpandSelection) },
        onLongPressNode = { _, _ -> controller.dispatch(EditorCommand.ExpandSelection) },
        onBalancedSelect = { a, f -> controller.dispatch(EditorCommand.SetBalancedSelection(a, f)) },
        onMoveRange = { from, to -> controller.dispatch(EditorCommand.MoveRange(from, to)) },
        onStructureAction = { cmd -> controller.dispatch(cmd) },
        modifier = Modifier
            .fillMaxWidth()
            .semantics(mergeDescendants = true) {}
            .focusRequester(focus)
            .onFocusChanged { focused = it.isFocused }
            .onPreviewKeyEvent { event ->
                focused && active && handleHardwareKeyEvent(event, controller) { clipboard.getText()?.text }
            }
            .focusable()
            .then(if (focused) Modifier.border(1.dp, MaterialTheme.colorScheme.primary, MaterialTheme.shapes.small) else Modifier)
            .padding(vertical = 8.dp),
    )
}

@OptIn(ExperimentalMaterial3Api::class)
@Composable
private fun InputTopBar(
    strings: UiStrings,
    keyboardVisible: Boolean,
    showFallbackClear: Boolean,
    onClearAll: () -> Unit,
    onToggleKeyboard: () -> Unit,
    onOpenExamples: () -> Unit,
    onOpenHistory: () -> Unit,
    onOpenSettings: () -> Unit,
) {
    TopAppBar(
        colors = TopAppBarDefaults.topAppBarColors(containerColor = MaterialTheme.colorScheme.background),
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
            if (showFallbackClear) {
                IconButton(onClick = onClearAll) {
                    Icon(RustMathIcons.Close, contentDescription = strings.clearAllLabel)
                }
            }
            IconButton(onClick = onOpenExamples) {
                Icon(RustMathIcons.Examples, contentDescription = strings.examplesTitle)
            }
            IconButton(onClick = onToggleKeyboard) {
                Icon(
                    RustMathIcons.KeyboardToggle,
                    contentDescription = strings.toggleKeyboardLabel,
                    tint = if (keyboardVisible) {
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
}
