package org.rustmath.ui.screens.steps

import androidx.compose.animation.AnimatedVisibility
import androidx.compose.animation.fadeIn
import androidx.compose.animation.fadeOut
import androidx.compose.animation.scaleIn
import androidx.compose.animation.scaleOut
import androidx.compose.animation.slideInVertically
import androidx.compose.animation.slideOutVertically
import androidx.compose.animation.core.tween
import androidx.compose.foundation.BorderStroke
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.PaddingValues
import androidx.compose.foundation.layout.Spacer
import androidx.compose.foundation.layout.defaultMinSize
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.navigationBarsPadding
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.size
import androidx.compose.foundation.layout.width
import androidx.compose.foundation.shape.CircleShape
import androidx.compose.foundation.shape.RoundedCornerShape
import androidx.compose.material3.Button
import androidx.compose.material3.ButtonDefaults
import androidx.compose.material3.Icon
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Surface
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.text.font.FontWeight
import androidx.compose.ui.unit.dp
import org.rustmath.ui.i18n.UiStrings
import org.rustmath.ui.icons.RustMathIcons

/**
 * Floating bottom Material 3 walkthrough bar guiding the learner across steps and substeps.
 *
 * Uses a single high-emphasis primary pill CTA ("Explain steps ->" / "Next step") paired with an
 * elevated circular back button, respecting edge-to-edge navigation-bar insets.
 */
@Composable
internal fun StepGuideControls(
    mode: GuideControlsMode,
    strings: UiStrings,
    onPrevious: () -> Unit,
    onNext: () -> Unit,
    modifier: Modifier = Modifier,
) {
    val scheme = MaterialTheme.colorScheme
    val visible = mode != GuideControlsMode.HIDDEN
    val showBack = mode == GuideControlsMode.WALKING || mode == GuideControlsMode.AT_SOLUTION
    val showPrimary = mode == GuideControlsMode.INITIAL || mode == GuideControlsMode.WALKING

    AnimatedVisibility(
        visible = visible,
        enter = slideInVertically(tween(240, easing = M3EmphasizedEasing)) { it / 2 } + fadeIn(tween(180)),
        exit = slideOutVertically(tween(200, easing = M3EmphasizedEasing)) { it / 2 } + fadeOut(tween(140)),
        modifier = modifier
            .fillMaxWidth()
            .navigationBarsPadding()
            .padding(horizontal = 20.dp, vertical = 16.dp),
    ) {
        Box(
            modifier = Modifier
                .fillMaxWidth()
                .defaultMinSize(minHeight = 52.dp),
        ) {
            AnimatedVisibility(
                visible = showBack,
                enter = scaleIn(tween(180, easing = M3EmphasizedEasing)) + fadeIn(tween(150)),
                exit = scaleOut(tween(150)) + fadeOut(tween(120)),
                modifier = Modifier.align(Alignment.CenterStart),
            ) {
                Surface(
                    onClick = onPrevious,
                    shape = CircleShape,
                    color = scheme.surfaceContainerHigh,
                    contentColor = scheme.onSurface,
                    shadowElevation = 4.dp,
                    border = BorderStroke(1.dp, scheme.outlineVariant.copy(alpha = 0.5f)),
                    modifier = Modifier.size(48.dp),
                ) {
                    Box(contentAlignment = Alignment.Center) {
                        Icon(
                            imageVector = RustMathIcons.ArrowBack,
                            contentDescription = strings.previousStep,
                            modifier = Modifier.size(20.dp),
                        )
                    }
                }
            }

            AnimatedVisibility(
                visible = showPrimary,
                enter = scaleIn(tween(200, easing = M3EmphasizedEasing)) + fadeIn(tween(160)),
                exit = scaleOut(tween(160)) + fadeOut(tween(120)),
                modifier = Modifier.align(Alignment.Center),
            ) {
                val isInitial = mode == GuideControlsMode.INITIAL
                Button(
                    onClick = onNext,
                    shape = RoundedCornerShape(28.dp),
                    elevation = ButtonDefaults.buttonElevation(defaultElevation = 5.dp, pressedElevation = 2.dp),
                    contentPadding = PaddingValues(horizontal = 24.dp, vertical = 13.dp),
                    colors = ButtonDefaults.buttonColors(
                        containerColor = scheme.primary,
                        contentColor = scheme.onPrimary,
                    ),
                    modifier = Modifier.defaultMinSize(minHeight = 48.dp),
                ) {
                    Text(
                        text = if (isInitial) strings.explainSteps else strings.nextStepGuide,
                        style = MaterialTheme.typography.titleMedium,
                        fontWeight = FontWeight.SemiBold,
                    )
                    if (isInitial) {
                        Spacer(Modifier.width(8.dp))
                        Icon(
                            imageVector = RustMathIcons.ArrowForward,
                            contentDescription = null,
                            modifier = Modifier.size(18.dp),
                        )
                    }
                }
            }
        }
    }
}
