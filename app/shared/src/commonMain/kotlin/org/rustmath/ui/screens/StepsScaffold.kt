package org.rustmath.ui.screens

import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.BoxScope
import androidx.compose.foundation.layout.PaddingValues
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
import androidx.compose.material3.TopAppBar
import androidx.compose.material3.TopAppBarDefaults
import androidx.compose.runtime.Composable
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.remember
import androidx.compose.runtime.setValue
import androidx.compose.ui.Modifier
import androidx.compose.ui.input.nestedscroll.nestedScroll
import androidx.compose.ui.text.style.TextOverflow
import androidx.compose.ui.unit.dp
import org.rustmath.export.SolutionExporter
import org.rustmath.model.SolveResponse
import org.rustmath.ui.glass.conditionalEdgeFade
import org.rustmath.ui.i18n.UiStrings
import org.rustmath.ui.icons.RustMathIcons
import org.rustmath.ui.screens.steps.ExportMenuButton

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
            TopAppBar(
                scrollBehavior = scrollBehavior,
                colors = TopAppBarDefaults.topAppBarColors(
                    containerColor = MaterialTheme.colorScheme.background,
                    scrolledContainerColor = MaterialTheme.colorScheme.surfaceContainer,
                ),
                navigationIcon = {
                    IconButton(onClick = onBack, modifier = Modifier.size(48.dp)) {
                        Icon(RustMathIcons.ArrowBack, contentDescription = strings.previousStep)
                    }
                },
                title = { Text(strings.stepsTitle, maxLines = 1, overflow = TextOverflow.Ellipsis) },
                actions = {
                    if (onShowPlot != null) {
                        IconButton(onClick = onShowPlot, modifier = Modifier.size(48.dp)) {
                            Icon(RustMathIcons.Graph, contentDescription = strings.jumpToGraph)
                        }
                    }
                    SolutionActions(response, safeIdx, strings, onBack, onOpenInEditor, onCopySolution)
                },
            )
        },
    ) { padding ->
        Box(modifier = Modifier.fillMaxSize().padding(padding), content = content)
    }
}

@Composable
internal fun StepsList(listState: LazyListState, content: LazyListScope.() -> Unit) {
    val listBg = MaterialTheme.colorScheme.background
    LazyColumn(
        state = listState,
        contentPadding = PaddingValues(top = 4.dp, bottom = 104.dp),
        modifier = Modifier
            .fillMaxSize()
            .conditionalEdgeFade(
                canScrollStart = { listState.canScrollBackward },
                canScrollEnd = { listState.canScrollForward },
                fadeColor = listBg,
                fadeLength = 16.dp,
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
