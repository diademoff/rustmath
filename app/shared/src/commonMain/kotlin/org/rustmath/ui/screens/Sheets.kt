package org.rustmath.ui.screens

import androidx.compose.foundation.clickable
import androidx.compose.foundation.horizontalScroll
import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.Row
import androidx.compose.foundation.layout.Spacer
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.height
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.lazy.LazyColumn
import androidx.compose.foundation.lazy.items
import androidx.compose.foundation.rememberScrollState
import androidx.compose.foundation.shape.RoundedCornerShape
import androidx.compose.material3.ExperimentalMaterial3Api
import androidx.compose.material3.FilterChip
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.ModalBottomSheet
import androidx.compose.material3.Surface
import androidx.compose.material3.Switch
import androidx.compose.material3.Text
import androidx.compose.material3.TextButton
import androidx.compose.runtime.Composable
import androidx.compose.runtime.CompositionLocalProvider
import androidx.compose.runtime.remember
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.unit.dp
import androidx.compose.ui.unit.sp
import org.rustmath.editor.io.TextToAstParser
import org.rustmath.model.LocaleDto
import org.rustmath.state.BuiltinExamples
import org.rustmath.state.ExampleItem
import org.rustmath.state.HistoryEntry
import org.rustmath.state.RustMathController
import org.rustmath.ui.i18n.UiStrings
import org.rustmath.ui.math.DisplayText
import org.rustmath.ui.math.LocalMathFonts
import org.rustmath.ui.math.MathFormulaView
import org.rustmath.ui.math.TextSpansView
import org.rustmath.ui.math.rememberMathFontSet
import org.rustmath.ui.theme.ThemeMode

@OptIn(ExperimentalMaterial3Api::class)
@Composable
fun ExamplesSheet(
    locale: LocaleDto,
    strings: UiStrings,
    onSelect: (ExampleItem) -> Unit,
    onDismiss: () -> Unit,
) {
    ModalBottomSheet(onDismissRequest = onDismiss) {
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
                items(BuiltinExamples.all) { item ->
                    val ast = remember(item.protocol) { TextToAstParser.parse(item.protocol) }
                    Surface(
                        shape = RoundedCornerShape(14.dp),
                        color = MaterialTheme.colorScheme.surfaceContainerLow,
                        modifier = Modifier
                            .fillMaxWidth()
                            .clickable {
                                onSelect(item)
                                onDismiss()
                            },
                    ) {
                        Column(
                            verticalArrangement = Arrangement.spacedBy(6.dp),
                            modifier = Modifier.padding(14.dp),
                        ) {
                            Text(
                                text = if (locale == LocaleDto.RU) item.titleRu else item.titleEn,
                                style = MaterialTheme.typography.labelLarge,
                                color = MaterialTheme.colorScheme.primary,
                            )
                            Box(modifier = Modifier.horizontalScroll(rememberScrollState())) {
                                MathFormulaView(root = ast, baseFontSize = 18.sp)
                            }
                        }
                    }
                }
                item { Spacer(Modifier.height(24.dp)) }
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
) {
    ModalBottomSheet(onDismissRequest = onDismiss) {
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
                    TextButton(onClick = onClear) { Text(strings.clearHistory) }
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
                LazyColumn(
                    verticalArrangement = Arrangement.spacedBy(8.dp),
                    modifier = Modifier.fillMaxWidth(),
                ) {
                    items(entries, key = { it.protocol }) { entry ->
                        Surface(
                            shape = RoundedCornerShape(14.dp),
                            color = MaterialTheme.colorScheme.surfaceContainerLow,
                            modifier = Modifier
                                .fillMaxWidth()
                                .clickable {
                                    onSelect(entry)
                                    onDismiss()
                                },
                        ) {
                            Column(
                                verticalArrangement = Arrangement.spacedBy(4.dp),
                                modifier = Modifier.padding(14.dp),
                            ) {
                                Box(modifier = Modifier.horizontalScroll(rememberScrollState())) {
                                    MathFormulaView(root = entry.root, baseFontSize = 18.sp)
                                }
                                if (entry.answerSpans.isNotEmpty()) {
                                    val mathFonts = rememberMathFontSet()
                                    CompositionLocalProvider(LocalMathFonts provides mathFonts) {
                                        Row(
                                            verticalAlignment = Alignment.CenterVertically,
                                            horizontalArrangement = Arrangement.spacedBy(4.dp),
                                            modifier = Modifier.horizontalScroll(rememberScrollState()),
                                        ) {
                                            DisplayText("=", 16.sp, MaterialTheme.colorScheme.primary)
                                            TextSpansView(
                                                spans = entry.answerSpans,
                                                textStyle = MaterialTheme.typography.labelLarge,
                                                mathFontSize = 16.sp,
                                                textColor = MaterialTheme.colorScheme.primary,
                                                showDiffHighlights = false,
                                            )
                                        }
                                    }
                                } else {
                                    Text(
                                        text = "= ${entry.answer}",
                                        style = MaterialTheme.typography.labelLarge,
                                        color = MaterialTheme.colorScheme.primary,
                                    )
                                }
                            }
                        }
                    }
                    item { Spacer(Modifier.height(24.dp)) }
                }
            }
        }
    }
}

@OptIn(ExperimentalMaterial3Api::class)
@Composable
fun SettingsSheet(
    controller: RustMathController,
    strings: UiStrings,
    onDismiss: () -> Unit,
) {
    ModalBottomSheet(onDismissRequest = onDismiss) {
        Column(
            verticalArrangement = Arrangement.spacedBy(16.dp),
            modifier = Modifier
                .fillMaxWidth()
                .padding(horizontal = 20.dp, vertical = 8.dp),
        ) {
            Text(text = strings.settingsTitle, style = MaterialTheme.typography.titleLarge)

            Column(verticalArrangement = Arrangement.spacedBy(6.dp)) {
                Text(text = strings.languageLabel, style = MaterialTheme.typography.labelLarge)
                Row(horizontalArrangement = Arrangement.spacedBy(8.dp)) {
                    FilterChip(
                        selected = controller.locale == LocaleDto.RU,
                        onClick = { controller.updateLocale(LocaleDto.RU) },
                        label = { Text("Русский") },
                    )
                    FilterChip(
                        selected = controller.locale == LocaleDto.EN,
                        onClick = { controller.updateLocale(LocaleDto.EN) },
                        label = { Text("English") },
                    )
                }
            }

            Column(verticalArrangement = Arrangement.spacedBy(6.dp)) {
                Text(text = strings.themeLabel, style = MaterialTheme.typography.labelLarge)
                Row(horizontalArrangement = Arrangement.spacedBy(8.dp)) {
                    FilterChip(
                        selected = controller.themeMode == ThemeMode.SYSTEM,
                        onClick = { controller.updateThemeMode(ThemeMode.SYSTEM) },
                        label = { Text(strings.themeSystem) },
                    )
                    FilterChip(
                        selected = controller.themeMode == ThemeMode.LIGHT,
                        onClick = { controller.updateThemeMode(ThemeMode.LIGHT) },
                        label = { Text(strings.themeLight) },
                    )
                    FilterChip(
                        selected = controller.themeMode == ThemeMode.DARK,
                        onClick = { controller.updateThemeMode(ThemeMode.DARK) },
                        label = { Text(strings.themeDark) },
                    )
                }
            }

            Row(
                verticalAlignment = Alignment.CenterVertically,
                horizontalArrangement = Arrangement.SpaceBetween,
                modifier = Modifier.fillMaxWidth(),
            ) {
                Text(text = strings.dynamicColorLabel, style = MaterialTheme.typography.bodyLarge)
                Switch(
                    checked = controller.useDynamicColor,
                    onCheckedChange = { controller.updateUseDynamicColor(it) },
                )
            }

            Row(
                verticalAlignment = Alignment.CenterVertically,
                horizontalArrangement = Arrangement.SpaceBetween,
                modifier = Modifier.fillMaxWidth(),
            ) {
                Text(text = strings.expandAllSubstepsLabel, style = MaterialTheme.typography.bodyLarge)
                Switch(
                    checked = controller.expandAllSubstepsByDefault,
                    onCheckedChange = { expand ->
                        controller.updateStepDetailLevel(
                            if (expand) org.rustmath.state.StepDetailLevel.DETAILED
                            else org.rustmath.state.StepDetailLevel.STANDARD,
                        )
                    },
                )
            }

            Row(
                verticalAlignment = Alignment.CenterVertically,
                horizontalArrangement = Arrangement.SpaceBetween,
                modifier = Modifier.fillMaxWidth(),
            ) {
                Text(text = strings.mixedFractionsInAnswersLabel, style = MaterialTheme.typography.bodyLarge)
                Switch(
                    checked = controller.mixedFractionsInAnswers,
                    onCheckedChange = { controller.updateMixedFractionsInAnswers(it) },
                )
            }

            Text(
                text = "RustMath native engine v${controller.bridgeVersion}",
                style = MaterialTheme.typography.labelMedium,
                color = MaterialTheme.colorScheme.onSurfaceVariant,
            )

            Spacer(Modifier.height(20.dp))
        }
    }
}

