package org.rustmath.ui.screens

import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.Row
import androidx.compose.foundation.layout.Spacer
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.size
import androidx.compose.foundation.layout.width
import androidx.compose.material3.Button
import androidx.compose.material3.Icon
import androidx.compose.material3.LinearProgressIndicator
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.OutlinedButton
import androidx.compose.material3.Surface
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import org.rustmath.ui.i18n.UiStrings
import org.rustmath.ui.icons.RustMathIcons
import org.rustmath.ui.motion.FluidMotion
import org.rustmath.ui.motion.lazyAnimateFloatAsState
import org.rustmath.ui.theme.FluidShapes
import org.rustmath.ui.theme.FluidSize
import org.rustmath.ui.theme.FluidSpacing

/** Step-by-step navigation bar shown while focus mode is active. */
@Composable
fun FocusModeView(
    currentIndex: Int,
    total: Int,
    strings: UiStrings,
    onPrevious: () -> Unit,
    onNext: () -> Unit,
) {
    val progress = lazyAnimateFloatAsState(((currentIndex + 1f) / total.coerceAtLeast(1)).coerceIn(0f, 1f), FluidMotion.NavFade)
    Surface(
        color = MaterialTheme.colorScheme.surfaceContainer,
    ) {
        Column(modifier = Modifier.fillMaxWidth()) {
            LinearProgressIndicator(
                progress = { progress.value },
                modifier = Modifier.fillMaxWidth(),
            )
            Row(
                verticalAlignment = Alignment.CenterVertically,
                horizontalArrangement = Arrangement.SpaceBetween,
                modifier = Modifier
                    .fillMaxWidth()
                    .padding(horizontal = FluidSpacing.Screen, vertical = FluidSpacing.Medium),
            ) {
                OutlinedButton(
                    onClick = onPrevious,
                    enabled = currentIndex > 0,
                    shape = FluidShapes.Pill,
                ) {
                    Icon(RustMathIcons.ArrowBack, contentDescription = strings.previousStep, modifier = Modifier.size(FluidSize.IconMedium))
                }
                Text(
                    text = strings.stepOf(currentIndex + 1, total),
                    style = MaterialTheme.typography.labelLarge,
                    color = MaterialTheme.colorScheme.onSurfaceVariant,
                )
                Button(onClick = onNext, shape = FluidShapes.Pill) {
                    Text(strings.nextStep)
                    Spacer(Modifier.width(FluidSpacing.Small))
                    Icon(RustMathIcons.ArrowForward, contentDescription = null, modifier = Modifier.size(FluidSize.IconMedium))
                }
            }
        }
    }
}
