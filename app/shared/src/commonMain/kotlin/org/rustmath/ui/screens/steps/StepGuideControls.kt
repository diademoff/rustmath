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
import androidx.compose.ui.layout.onSizeChanged
import androidx.compose.ui.platform.LocalDensity
import androidx.compose.ui.text.font.FontWeight
import androidx.compose.ui.text.style.TextAlign
import androidx.compose.ui.unit.Dp
import androidx.compose.ui.unit.IntOffset
import org.rustmath.ui.glass.opticalGlassChrome
import org.rustmath.ui.glass.progressiveGlassScrim
import org.rustmath.ui.i18n.UiStrings
import org.rustmath.ui.icons.RustMathIcons
import org.rustmath.ui.motion.FluidMotion
import org.rustmath.ui.motion.LocalMotionScale
import org.rustmath.ui.motion.pressBounce
import org.rustmath.ui.motion.rememberFluidHaptics
import org.rustmath.ui.theme.FluidElevation
import org.rustmath.ui.theme.FluidEmphasis
import org.rustmath.ui.theme.FluidShapes
import org.rustmath.ui.theme.FluidSize
import org.rustmath.ui.theme.FluidSpacing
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
    onClearanceChange: (Dp) -> Unit = {},
) {
    val density = LocalDensity.current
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
                .onSizeChanged { onClearanceChange(with(density) { it.height.toDp() } + FluidSize.EdgeFade) }
                .progressiveGlassScrim(baseColor = scheme.background, maxAlpha = FluidEmphasis.GuideScrim, fromBottom = true)
                .navigationBarsPadding()
                .padding(horizontal = FluidSpacing.FloatingControls, vertical = FluidSpacing.Standard)
                .defaultMinSize(minHeight = FluidSize.TouchTarget),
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
        shadowElevation = FluidElevation.Raised,
        modifier = Modifier.padding(end = FluidSpacing.Small).size(FluidSize.TouchTarget).pressBounce(),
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
            Icon(RustMathIcons.ArrowBack, strings.previousStep, Modifier.size(FluidSize.IconMedium))
        }
    }
}

@Composable
private fun PrimaryStepButton(strings: UiStrings, isInitial: Boolean, onClick: () -> Unit) {
    Button(
        onClick = onClick,
        shape = FluidShapes.Pill,
        elevation = ButtonDefaults.buttonElevation(defaultElevation = FluidElevation.Raised, pressedElevation = FluidElevation.Pressed),
        contentPadding = PaddingValues(horizontal = FluidSpacing.Section, vertical = FluidSpacing.Medium),
        modifier = Modifier.defaultMinSize(minHeight = FluidSize.TouchTarget).pressBounce(),
    ) {
        Text(
            text = if (isInitial) strings.explainSteps else strings.nextStepGuide,
            style = MaterialTheme.typography.titleMedium,
            fontWeight = FontWeight.SemiBold,
            textAlign = TextAlign.Center,
            modifier = Modifier.weight(1f, fill = false),
        )
        if (isInitial) {
            Spacer(Modifier.width(FluidSpacing.Small))
            Icon(RustMathIcons.ArrowForward, null, Modifier.size(FluidSize.IconMedium))
        }
    }
}
