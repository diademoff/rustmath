package org.rustmath.ui.screens.steps

import androidx.compose.animation.AnimatedVisibility
import androidx.compose.animation.core.VisibilityThreshold
import androidx.compose.animation.fadeIn
import androidx.compose.animation.fadeOut
import androidx.compose.animation.scaleIn
import androidx.compose.animation.scaleOut
import androidx.compose.animation.slideInVertically
import androidx.compose.animation.slideOutVertically
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.PaddingValues
import androidx.compose.foundation.layout.Row
import androidx.compose.foundation.layout.Spacer
import androidx.compose.foundation.layout.defaultMinSize
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.navigationBarsPadding
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.size
import androidx.compose.foundation.layout.width
import androidx.compose.foundation.layout.wrapContentWidth
import androidx.compose.foundation.shape.CircleShape
import androidx.compose.material3.Button
import androidx.compose.material3.ButtonDefaults
import androidx.compose.material3.Icon
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Surface
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.text.style.TextAlign
import androidx.compose.ui.text.font.FontWeight
import androidx.compose.ui.unit.IntOffset
import androidx.compose.ui.unit.dp
import org.rustmath.ui.glass.opticalGlassChrome
import org.rustmath.ui.glass.progressiveGlassScrim
import org.rustmath.ui.i18n.UiStrings
import org.rustmath.ui.icons.RustMathIcons
import org.rustmath.ui.motion.FluidMotion
import org.rustmath.ui.motion.LocalMotionScale
import org.rustmath.ui.motion.pressBounce
import org.rustmath.ui.motion.rememberFluidHaptics
import org.rustmath.ui.theme.FluidShapes
import org.rustmath.ui.theme.LocalIsDarkTheme

/**
 * Floating bottom Material 3 walkthrough bar guiding the learner across steps and substeps.
 *
 * Uses a single high-emphasis primary pill CTA ("Explain steps ->" / "Next step") paired with an
 * elevated circular back button, respecting edge-to-edge navigation-bar insets. The smoothstep
 * backdrop scrim lives inside [AnimatedVisibility] so it slides and fades with the controls.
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
    val motionScale = LocalMotionScale.current
    val haptics = rememberFluidHaptics()
    val chrome = FluidMotion.HeaderChrome.spec(motionScale, IntOffset.VisibilityThreshold)
    val snappy = FluidMotion.Snappy.float(motionScale)
    val fade = FluidMotion.NavFade.float(motionScale)

    AnimatedVisibility(
        visible = visible,
        enter = slideInVertically(chrome) { it / 2 } + fadeIn(fade),
        exit = slideOutVertically(chrome) { it / 2 } + fadeOut(fade),
        modifier = modifier.fillMaxWidth(),
    ) {
        // Scrim and padding sit inside AnimatedVisibility so enter/exit fades apply to the scrim too.
        Row(
            verticalAlignment = Alignment.CenterVertically,
            modifier = Modifier
                .fillMaxWidth()
                .progressiveGlassScrim(baseColor = scheme.background, maxAlpha = 0.92f, fromBottom = true)
                .navigationBarsPadding()
                .padding(horizontal = 20.dp, vertical = 16.dp)
                .defaultMinSize(minHeight = 52.dp),
        ) {
            AnimatedVisibility(
                visible = showBack,
                enter = scaleIn(snappy) + fadeIn(fade),
                exit = scaleOut(snappy) + fadeOut(fade),
            ) {
                PreviousStepButton(strings) { haptics.tick(); onPrevious() }
            }

            AnimatedVisibility(
                visible = showPrimary,
                enter = scaleIn(snappy) + fadeIn(fade),
                exit = scaleOut(snappy) + fadeOut(fade),
                modifier = Modifier.weight(1f).wrapContentWidth(),
            ) {
                PrimaryStepButton(strings, mode == GuideControlsMode.INITIAL) { haptics.tick(); onNext() }
            }
        }
    }
}

@Composable
private fun PreviousStepButton(strings: UiStrings, onClick: () -> Unit) {
    val scheme = MaterialTheme.colorScheme
    Surface(
        onClick = onClick,
        shape = CircleShape,
        color = scheme.surfaceContainerHigh,
        contentColor = scheme.onSurface,
        shadowElevation = 4.dp,
        modifier = Modifier.padding(end = 8.dp).size(48.dp).pressBounce(),
    ) {
        Box(
            contentAlignment = Alignment.Center,
            modifier = Modifier.opticalGlassChrome(
                shape = CircleShape,
                tint = Color.Transparent,
                darkTheme = LocalIsDarkTheme.current,
                clip = false,
            ),
        ) {
            Icon(RustMathIcons.ArrowBack, strings.previousStep, Modifier.size(20.dp))
        }
    }
}

@Composable
private fun PrimaryStepButton(strings: UiStrings, isInitial: Boolean, onClick: () -> Unit) {
    Button(
        onClick = onClick,
        shape = FluidShapes.Pill,
        elevation = ButtonDefaults.buttonElevation(defaultElevation = 5.dp, pressedElevation = 2.dp),
        contentPadding = PaddingValues(horizontal = 24.dp, vertical = 13.dp),
        modifier = Modifier.defaultMinSize(minHeight = 48.dp).pressBounce(),
    ) {
        Text(
            text = if (isInitial) strings.explainSteps else strings.nextStepGuide,
            style = MaterialTheme.typography.titleMedium,
            fontWeight = FontWeight.SemiBold,
            textAlign = TextAlign.Center,
            modifier = Modifier.weight(1f, fill = false),
        )
        if (isInitial) {
            Spacer(Modifier.width(8.dp))
            Icon(RustMathIcons.ArrowForward, null, Modifier.size(18.dp))
        }
    }
}
