package org.rustmath.ui.screens

import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.BoxScope
import androidx.compose.foundation.layout.PaddingValues
import androidx.compose.foundation.layout.consumeWindowInsets
import androidx.compose.foundation.layout.fillMaxSize
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.size
import androidx.compose.foundation.lazy.LazyColumn
import androidx.compose.foundation.lazy.LazyListScope
import androidx.compose.foundation.lazy.LazyListState
import androidx.compose.material3.ExperimentalMaterial3Api
import androidx.compose.material3.Icon
import androidx.compose.material3.IconButton
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Scaffold
import androidx.compose.material3.Text
import androidx.compose.material3.TextButton
import androidx.compose.material3.TopAppBarDefaults
import androidx.compose.runtime.Composable
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.remember
import androidx.compose.runtime.setValue
import androidx.compose.ui.Modifier
import androidx.compose.ui.input.nestedscroll.nestedScroll
import androidx.compose.ui.unit.Dp
import org.rustmath.export.SolutionExporter
import org.rustmath.model.SolveResponse
import org.rustmath.ui.components.StepTopBar
import org.rustmath.ui.glass.conditionalEdgeFade
import org.rustmath.ui.i18n.UiStrings
import org.rustmath.ui.icons.RustMathIcons
import org.rustmath.ui.screens.steps.ExportMenuButton
import org.rustmath.ui.theme.FluidSize
import org.rustmath.ui.theme.FluidSpacing

@OptIn(ExperimentalMaterial3Api::class)
@Composable
internal fun StepsScaffold(
    response: SolveResponse,
    safeIdx: Int,
    strings: UiStrings,
    onBack: () -> Unit,
    onOpenInEditor: ((String) -> Unit)?,
    onCopySolution: (String) -> Unit,
    onShowPlot: (() -> Unit)?,
    content: @Composable BoxScope.() -> Unit,
) {
    val scrollBehavior = TopAppBarDefaults.pinnedScrollBehavior()
    Scaffold(
        modifier = Modifier.fillMaxSize().nestedScroll(scrollBehavior.nestedScrollConnection),
        containerColor = MaterialTheme.colorScheme.background,
        topBar = {
            StepTopBar(
                title = strings.stepsTitle,
                strings = strings,
                onBack = onBack,
                scrollBehavior = scrollBehavior,
                actions = {
                    if (onShowPlot != null) {
                        IconButton(onClick = onShowPlot, modifier = Modifier.size(FluidSize.TouchTarget)) {
                            Icon(RustMathIcons.Graph, contentDescription = strings.jumpToGraph)
                        }
                    }
                    SolutionActions(response, safeIdx, strings, onBack, onOpenInEditor, onCopySolution)
                },
            )
        },
    ) { padding ->
        Box(modifier = Modifier.fillMaxSize().padding(padding).consumeWindowInsets(padding), content = content)
    }
}

@Composable
internal fun StepsList(listState: LazyListState, clearance: Dp, content: LazyListScope.() -> Unit) {
    val listBg = MaterialTheme.colorScheme.background
    LazyColumn(
        state = listState,
        contentPadding = PaddingValues(top = FluidSpacing.Tight, bottom = clearance),
        modifier = Modifier
            .fillMaxSize()
            .conditionalEdgeFade(
                canScrollStart = { listState.canScrollBackward },
                canScrollEnd = { listState.canScrollForward },
                fadeColor = listBg,
                fadeLength = FluidSize.EdgeFade,
                vertical = true,
            ),
        content = content,
    )
}

@Composable
private fun SolutionActions(
    response: SolveResponse,
    safeIdx: Int,
    strings: UiStrings,
    onBack: () -> Unit,
    onOpenInEditor: ((String) -> Unit)?,
    onCopySolution: (String) -> Unit,
) {
    val problem = response.problemDisplay?.takeIf { response.verify.passed }
    var exportMenuOpen by remember { mutableStateOf(false) }
    if (onOpenInEditor != null && (problem != null || response.editorProtocol.isNotBlank())) {
        TextButton(onClick = {
            if (response.editorProtocol.isEmpty()) onBack() else onOpenInEditor(response.editorProtocol)
        }) {
            Text(strings.openInEditor, style = MaterialTheme.typography.labelLarge)
        }
    }
    ExportMenuButton(
        expanded = exportMenuOpen,
        strings = strings,
        onExpand = { exportMenuOpen = true },
        onDismiss = { exportMenuOpen = false },
        onUnicode = {
            onCopySolution(SolutionExporter.exportUnicode(response, safeIdx, strings))
            exportMenuOpen = false
        },
        onMarkdown = {
            onCopySolution(SolutionExporter.exportMarkdown(response, safeIdx, strings))
            exportMenuOpen = false
        },
        onLatex = {
            onCopySolution(SolutionExporter.exportLatex(response, safeIdx, strings))
            exportMenuOpen = false
        },
    )
}
