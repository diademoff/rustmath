package org.rustmath.ui.screens

import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.ExperimentalLayoutApi
import androidx.compose.foundation.layout.FlowRow
import androidx.compose.foundation.layout.Row
import androidx.compose.foundation.layout.Spacer
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.height
import androidx.compose.foundation.layout.heightIn
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.rememberScrollState
import androidx.compose.foundation.selection.toggleable
import androidx.compose.foundation.verticalScroll
import androidx.compose.material3.ExperimentalMaterial3Api
import androidx.compose.material3.FilterChip
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.SheetState
import androidx.compose.material3.Switch
import androidx.compose.material3.Text
import androidx.compose.material3.rememberModalBottomSheetState
import androidx.compose.runtime.Composable
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.semantics.Role
import androidx.compose.ui.unit.dp
import org.rustmath.model.LocaleDto
import org.rustmath.state.RustMathController
import org.rustmath.state.StepDetailLevel
import org.rustmath.ui.glass.FluidModalBottomSheet
import org.rustmath.ui.i18n.EditorText
import org.rustmath.ui.i18n.UiStrings
import org.rustmath.ui.theme.ThemeMode

@OptIn(ExperimentalMaterial3Api::class)
@Composable
fun SettingsSheet(
    controller: RustMathController,
    strings: UiStrings,
    onDismiss: () -> Unit,
    sheetState: SheetState = rememberModalBottomSheetState(),
) {
    FluidModalBottomSheet(onDismissRequest = onDismiss, sheetState = sheetState) {
        Column(
            verticalArrangement = Arrangement.spacedBy(16.dp),
            modifier = Modifier
                .fillMaxWidth()
                .verticalScroll(rememberScrollState())
                .padding(horizontal = 20.dp, vertical = 8.dp),
        ) {
            Text(text = strings.settingsTitle, style = MaterialTheme.typography.titleLarge)

            LanguageOptions(controller, strings)
            ThemeOptions(controller, strings)
            SettingToggle(strings.dynamicColorLabel, controller.useDynamicColor, controller::updateUseDynamicColor)
            SettingToggle(EditorText.REDUCE_MOTION[controller.locale], controller.reduceMotion, controller::updateReduceMotion)
            SettingToggle(strings.expandAllSubstepsLabel, controller.expandAllSubstepsByDefault) { expand ->
                controller.updateStepDetailLevel(if (expand) StepDetailLevel.DETAILED else StepDetailLevel.STANDARD)
            }
            SettingToggle(
                strings.mixedFractionsInAnswersLabel, controller.mixedFractionsInAnswers, controller::updateMixedFractionsInAnswers,
            )

            Text(
                text = when (val version = controller.bridgeVersion) {
                    "unavailable", "unknown" -> EditorText.UNAVAILABLE[controller.locale]
                    else -> "${EditorText.ENGINE[controller.locale]} v$version"
                },
                style = MaterialTheme.typography.labelMedium,
                color = MaterialTheme.colorScheme.onSurfaceVariant,
            )

            Spacer(Modifier.height(20.dp))
        }
    }
}

@OptIn(ExperimentalLayoutApi::class)
@Composable
private fun LanguageOptions(controller: RustMathController, strings: UiStrings) {
    Column(verticalArrangement = Arrangement.spacedBy(6.dp)) {
        Text(text = strings.languageLabel, style = MaterialTheme.typography.labelLarge)
        FlowRow(horizontalArrangement = Arrangement.spacedBy(8.dp)) {
            for (language in listOf(null) + LocaleDto.entries) {
                FilterChip(
                    selected = controller.languageOverride == language,
                    onClick = { controller.updateLocale(language) },
                    label = { Text(language?.nativeName ?: EditorText.DEVICE_LANGUAGE[controller.locale]) },
                )
            }
        }
    }
}

@OptIn(ExperimentalLayoutApi::class)
@Composable
private fun ThemeOptions(controller: RustMathController, strings: UiStrings) {
    Column(verticalArrangement = Arrangement.spacedBy(6.dp)) {
        Text(text = strings.themeLabel, style = MaterialTheme.typography.labelLarge)
        FlowRow(horizontalArrangement = Arrangement.spacedBy(8.dp)) {
            for (mode in ThemeMode.entries) {
                val label = when (mode) {
                    ThemeMode.SYSTEM -> strings.themeSystem
                    ThemeMode.LIGHT -> strings.themeLight
                    ThemeMode.DARK -> strings.themeDark
                }
                FilterChip(
                    selected = controller.themeMode == mode,
                    onClick = { controller.updateThemeMode(mode) },
                    label = { Text(label) },
                )
            }
        }
    }
}

@Composable
private fun SettingToggle(label: String, checked: Boolean, onChange: (Boolean) -> Unit) {
    Row(
        verticalAlignment = Alignment.CenterVertically,
        horizontalArrangement = Arrangement.spacedBy(12.dp),
        modifier = Modifier.fillMaxWidth().heightIn(min = 48.dp)
            .toggleable(checked, role = Role.Switch, onValueChange = onChange),
    ) {
        Text(label, style = MaterialTheme.typography.bodyLarge, modifier = Modifier.weight(1f))
        Switch(checked = checked, onCheckedChange = null)
    }
}
