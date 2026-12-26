package org.rustmath.ui.motion

import androidx.compose.animation.core.Animatable
import androidx.compose.animation.core.FiniteAnimationSpec
import androidx.compose.runtime.Composable
import androidx.compose.runtime.CompositionLocalProvider
import androidx.compose.runtime.SideEffect
import androidx.compose.runtime.State
import androidx.compose.runtime.compositionLocalOf
import androidx.compose.runtime.remember
import androidx.compose.runtime.rememberCoroutineScope
import androidx.compose.runtime.rememberUpdatedState
import kotlinx.coroutines.CoroutineStart
import kotlinx.coroutines.launch

/**
 * Effective motion scale (OS animator scale multiplied by any in-app preference).
 * `0f` means reduced motion: transitions snap to their end state.
 */
val LocalMotionScale = compositionLocalOf { 1f }

/** `true` while a modal, sheet, or overlay covers this subtree; ticking effects should pause. */
val LocalBackgroundObscured = compositionLocalOf { false }

/** Reads the OS animator duration scale and keeps it in sync with accessibility settings. */
@Composable
expect fun rememberSystemMotionScale(): Float

/** Installs the motion scale and obscured flags for the whole app tree. */
@Composable
fun ProvideFluidMotion(
    obscured: Boolean = false,
    userMotionScale: Float = 1f,
    content: @Composable () -> Unit,
) {
    val scale = (rememberSystemMotionScale() * userMotionScale).coerceAtLeast(0f)
    CompositionLocalProvider(
        LocalMotionScale provides scale,
        LocalBackgroundObscured provides obscured,
    ) {
        ProvideMaterialMotion(reduced = scale == 0f, content = content)
    }
}

/** Marks a subtree as obscured while keeping any obscured state inherited from ancestors. */
@Composable
fun ProvideBackgroundObscured(obscured: Boolean, content: @Composable () -> Unit) {
    val inherited = LocalBackgroundObscured.current
    CompositionLocalProvider(LocalBackgroundObscured provides (inherited || obscured), content = content)
}

/**
 * List-row friendly replacement for `animateFloatAsState`: no channel or idle coroutine is
 * created on mount; a coroutine is launched only when [targetValue] actually changes.
 * Read the returned state inside layout/draw lambdas to skip recomposition.
 */
@Composable
fun lazyAnimateFloatAsState(
    targetValue: Float,
    token: SpringToken = FluidMotion.Snappy,
): State<Float> {
    val motionScale = LocalMotionScale.current
    return lazyAnimateFloatAsState(targetValue, token.float(motionScale))
}

@Composable
fun lazyAnimateFloatAsState(
    targetValue: Float,
    animationSpec: FiniteAnimationSpec<Float>,
): State<Float> {
    // Leaving the animated branch cancels its scope even when the target did not change.
    if (LocalMotionScale.current <= 0f) return rememberUpdatedState(targetValue)
    val animatable = remember { Animatable(targetValue) }
    val lastTarget = remember { FloatHolder(targetValue) }
    val scope = rememberCoroutineScope()
    SideEffect {
        if (lastTarget.value != targetValue) {
            lastTarget.value = targetValue
            scope.launch(start = CoroutineStart.UNDISPATCHED) {
                animatable.animateTo(targetValue, animationSpec)
            }
        }
    }
    return animatable.asState()
}

private class FloatHolder(var value: Float)
