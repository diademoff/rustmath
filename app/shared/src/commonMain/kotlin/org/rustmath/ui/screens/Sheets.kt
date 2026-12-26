package org.rustmath.ui.screens

import androidx.compose.foundation.clickable
import androidx.compose.foundation.horizontalScroll
import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.Row
import androidx.compose.foundation.layout.Spacer
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.height
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.lazy.LazyColumn
import androidx.compose.foundation.lazy.itemsIndexed
import androidx.compose.foundation.rememberScrollState
import androidx.compose.material3.ExperimentalMaterial3Api
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.SheetState
import androidx.compose.material3.Surface
import androidx.compose.material3.Text
import androidx.compose.material3.TextButton
import androidx.compose.material3.rememberModalBottomSheetState
import androidx.compose.runtime.Composable
import androidx.compose.runtime.CompositionLocalProvider
import androidx.compose.runtime.remember
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.platform.LocalLayoutDirection
import androidx.compose.ui.unit.Dp
import androidx.compose.ui.unit.LayoutDirection
import androidx.compose.ui.unit.dp
import androidx.compose.ui.unit.sp
import org.rustmath.editor.io.TextToAstParser
import org.rustmath.editor.model.RowNode
import org.rustmath.model.LocaleDto
import org.rustmath.state.BuiltinExamples
import org.rustmath.state.ExampleItem
import org.rustmath.state.HistoryEntry
import org.rustmath.ui.MathScroll
import org.rustmath.ui.glass.FluidModalBottomSheet
import org.rustmath.ui.glass.conditionalEdgeFade
import org.rustmath.ui.i18n.UiStrings
import org.rustmath.ui.math.DisplayText
import org.rustmath.ui.math.LocalMathFonts
import org.rustmath.ui.math.MathFormulaView
import org.rustmath.ui.math.TextSpansView
import org.rustmath.ui.math.rememberMathFontSet
import org.rustmath.ui.motion.PRESS_SCALE_ROW
import org.rustmath.ui.motion.pressBounce
import org.rustmath.ui.motion.rememberFluidHaptics
import org.rustmath.ui.theme.FluidShapes

@OptIn(ExperimentalMaterial3Api::class)
@Composable
fun ExamplesSheet(
    locale: LocaleDto,
    strings: UiStrings,
    onSelect: (ExampleItem) -> Unit,
    onDismiss: () -> Unit,
    sheetState: SheetState = rememberModalBottomSheetState(),
) {
    val haptics = rememberFluidHaptics()
    FluidModalBottomSheet(onDismissRequest = onDismiss, sheetState = sheetState) {
        Column(
            modifier = Modifier
                .fillMaxWidth()
                .padding(horizontal = 20.dp),
        ) {
            Text(text = strings.examplesTitle, style = MaterialTheme.typography.titleLarge)
            Spacer(Modifier.height(12.dp))
            LazyColumn(
                verticalArrangement = Arrangement.spacedBy(8.dp),
                modifier = Modifier.fillMaxWidth(),
            ) {
                itemsIndexed(
                    BuiltinExamples.all,
                    key = { idx, item -> "example_${idx}_${item.protocol}" },
                    contentType = { _, _ -> "example" },
                ) { _, item ->
                    val ast = remember(item.protocol) { TextToAstParser.parse(item.protocol) }
                    SheetCard(spacing = 6.dp, onClick = {
                        haptics.confirm()
                        onSelect(item)
                        onDismiss()
                    }) {
                        Text(
                            text = item.title(locale),
                            style = MaterialTheme.typography.labelLarge,
                            color = MaterialTheme.colorScheme.primary,
                        )
                        SheetFormula(ast)
                    }
                }
                item(key = "examples_tail", contentType = "spacer") { Spacer(Modifier.height(24.dp)) }
            }
        }
    }
}

@OptIn(ExperimentalMaterial3Api::class)
@Composable
fun HistorySheet(
    entries: List<HistoryEntry>,
    strings: UiStrings,
    onSelect: (HistoryEntry) -> Unit,
    onClear: () -> Unit,
    onDismiss: () -> Unit,
    sheetState: SheetState = rememberModalBottomSheetState(),
) {
    val haptics = rememberFluidHaptics()
    FluidModalBottomSheet(onDismissRequest = onDismiss, sheetState = sheetState) {
        Column(
            modifier = Modifier
                .fillMaxWidth()
                .padding(horizontal = 20.dp),
        ) {
            Row(
                verticalAlignment = Alignment.CenterVertically,
                horizontalArrangement = Arrangement.SpaceBetween,
                modifier = Modifier.fillMaxWidth(),
            ) {
                Text(text = strings.historyTitle, style = MaterialTheme.typography.titleLarge)
                if (entries.isNotEmpty()) {
                    TextButton(onClick = { haptics.confirm(); onClear() }) { Text(strings.clearHistory) }
                }
            }
            Spacer(Modifier.height(8.dp))
            if (entries.isEmpty()) {
                Text(
                    text = strings.historyEmpty,
                    style = MaterialTheme.typography.bodyMedium,
                    color = MaterialTheme.colorScheme.onSurfaceVariant,
                    modifier = Modifier.padding(vertical = 24.dp),
                )
            } else {
                HistoryList(entries) { entry ->
                    haptics.confirm()
                    onSelect(entry)
                    onDismiss()
                }
            }
        }
    }
}

@Composable
private fun HistoryList(entries: List<HistoryEntry>, onSelect: (HistoryEntry) -> Unit) {
    // Count from the oldest row so prepending a duplicate preserves existing keys.
    val keys = remember(entries) {
        val counts = mutableMapOf<String, Int>()
        entries.asReversed().map { entry ->
            val occurrence = counts[entry.protocol] ?: 0
            counts[entry.protocol] = occurrence + 1
            "$occurrence:${entry.protocol}"
        }.asReversed()
    }
    LazyColumn(
        verticalArrangement = Arrangement.spacedBy(8.dp),
        modifier = Modifier.fillMaxWidth(),
    ) {
        itemsIndexed(
            entries,
            key = { index, _ -> keys[index] },
            contentType = { _, _ -> "history_entry" },
        ) { _, entry ->
            SheetCard(spacing = 4.dp, onClick = { onSelect(entry) }) {
                SheetFormula(entry.root)
                HistoryAnswer(entry)
            }
        }
        item(key = "history_tail", contentType = "spacer") { Spacer(Modifier.height(24.dp)) }
    }
}

@Composable
private fun SheetCard(spacing: Dp, onClick: () -> Unit, content: @Composable () -> Unit) {
    Surface(
        shape = FluidShapes.CardCompact,
        color = MaterialTheme.colorScheme.surfaceContainerLow,
        modifier = Modifier
            .fillMaxWidth()
            .pressBounce(pressedScale = PRESS_SCALE_ROW)
            .clickable(onClick = onClick),
    ) {
        Column(
            verticalArrangement = Arrangement.spacedBy(spacing),
            modifier = Modifier.padding(14.dp),
        ) { content() }
    }
}

@Composable
private fun SheetFormula(root: RowNode) {
    val formulaScroll = rememberScrollState()
    val cardBg = MaterialTheme.colorScheme.surfaceContainerLow
    MathScroll(
        state = formulaScroll,
        modifier = Modifier
            .fillMaxWidth()
            .conditionalEdgeFade(
                canScrollStart = { formulaScroll.canScrollBackward },
                canScrollEnd = { formulaScroll.canScrollForward },
                fadeColor = cardBg,
            ),
    ) {
        MathFormulaView(root = root, baseFontSize = 18.sp)
    }
}

@Composable
private fun HistoryAnswer(entry: HistoryEntry) {
    if (entry.answerSpans.isEmpty()) {
        Text(
            text = "= ${entry.answer}",
            style = MaterialTheme.typography.labelLarge,
            color = MaterialTheme.colorScheme.primary,
        )
        return
    }
    val cardBg = MaterialTheme.colorScheme.surfaceContainerLow
    val mathFonts = rememberMathFontSet()
    val answerScroll = rememberScrollState()
    CompositionLocalProvider(
        LocalMathFonts provides mathFonts,
        LocalLayoutDirection provides LayoutDirection.Ltr,
    ) {
        Row(
            verticalAlignment = Alignment.CenterVertically,
            horizontalArrangement = Arrangement.spacedBy(4.dp),
            modifier = Modifier
                .fillMaxWidth()
                .conditionalEdgeFade(
                    canScrollStart = { answerScroll.canScrollBackward },
                    canScrollEnd = { answerScroll.canScrollForward },
                    fadeColor = cardBg,
                )
                .horizontalScroll(answerScroll),
        ) {
            DisplayText("=", 16.sp, MaterialTheme.colorScheme.primary)
            TextSpansView(
                scrollMath = false,
                spans = entry.answerSpans,
                textStyle = MaterialTheme.typography.labelLarge,
                mathFontSize = 16.sp,
                textColor = MaterialTheme.colorScheme.primary,
                showDiffHighlights = false,
            )
        }
    }
}
