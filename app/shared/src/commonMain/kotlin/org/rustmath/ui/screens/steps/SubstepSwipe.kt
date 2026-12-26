package org.rustmath.ui.screens.steps

import androidx.compose.animation.core.Animatable
import androidx.compose.animation.core.snap
import androidx.compose.foundation.gestures.detectHorizontalDragGestures
import androidx.compose.runtime.Composable
import androidx.compose.runtime.getValue
import androidx.compose.runtime.remember
import androidx.compose.runtime.rememberCoroutineScope
import androidx.compose.runtime.rememberUpdatedState
import androidx.compose.ui.Modifier
import androidx.compose.ui.graphics.graphicsLayer
import androidx.compose.ui.input.pointer.pointerInput
import androidx.compose.ui.input.pointer.util.VelocityTracker
import androidx.compose.ui.input.pointer.util.addPointerInputChange
import androidx.compose.ui.platform.LocalDensity
import androidx.compose.ui.platform.LocalLayoutDirection
import androidx.compose.ui.unit.LayoutDirection
import kotlin.math.abs
import kotlin.math.sqrt
import kotlinx.coroutines.CoroutineStart
import kotlinx.coroutines.launch
import org.rustmath.ui.motion.FluidMotion
import org.rustmath.ui.motion.LocalMotionScale
import org.rustmath.ui.motion.rememberFluidHaptics
import org.rustmath.ui.motion.rubberBand
import org.rustmath.ui.motion.velocityMatchedSpring
import org.rustmath.ui.theme.StepMetrics

/** Raw drag distance (px) that commits a substep change, matching the original swipe contract. */
private const val SWIPE_COMMIT_PX = 56f
private val NUDGE_BASE_OMEGA = sqrt(FluidMotion.Snappy.stiffness)
private const val NUDGE_MAX_OMEGA = 60f

/**
 * Horizontal substep swipe: the content follows the finger with asymptotic rubber-band
 * resistance, a threshold haptic fires when the commit distance is crossed, and release
 * settles back with a velocity-matched critically damped spring. The offset is applied in a
 * graphics layer only, so dragging never relayouts or recomposes the body.
 */
@Composable
internal fun Modifier.substepSwipe(
    rowIndex: Int,
    slideIndex: Int,
    slideCount: Int,
    onSelectSlide: (Int) -> Unit,
): Modifier {
    if (slideCount <= 1) return this
    val nudge = remember { Animatable(0f) }
    val scope = rememberCoroutineScope()
    val haptics by rememberUpdatedState(rememberFluidHaptics())
    val motionScale by rememberUpdatedState(LocalMotionScale.current)
    val reachPx by rememberUpdatedState(with(LocalDensity.current) { StepMetrics.SwipeReach.toPx() })
    val select by rememberUpdatedState(onSelectSlide)
    val direction = if (LocalLayoutDirection.current == LayoutDirection.Rtl) -1f else 1f

    fun settle(initialVelocityX: Float) {
        val offset = nudge.value
        val towardVelocity = if (offset > 0f) -initialVelocityX else initialVelocityX
        val spec = if (motionScale <= 0f) {
            snap()
        } else {
            velocityMatchedSpring(towardVelocity, abs(offset), NUDGE_BASE_OMEGA, NUDGE_MAX_OMEGA)
        }
        scope.launch { nudge.animateTo(0f, spec, initialVelocity = initialVelocityX) }
    }

    return this
        .graphicsLayer { translationX = nudge.value }
        .pointerInput(rowIndex, slideIndex, slideCount, direction) {
            var accum = 0f
            var armed = false
            val tracker = VelocityTracker()
            fun canMove(delta: Float) = (delta < 0f && slideIndex < slideCount - 1) || (delta > 0f && slideIndex > 0)
            try {
                detectHorizontalDragGestures(
                    onDragStart = {
                        accum = 0f
                        armed = false
                        tracker.resetTracking()
                    },
                    onDragEnd = {
                        val velocityX = tracker.calculateVelocity().x
                        settle(velocityX)
                        if (abs(accum) > SWIPE_COMMIT_PX && canMove(accum)) {
                            haptics.tick()
                            select(if (accum < 0f) slideIndex + 1 else slideIndex - 1)
                        }
                        accum = 0f
                    },
                    onDragCancel = {
                        accum = 0f
                        settle(0f)
                    },
                    onHorizontalDrag = { change, dragAmount ->
                        tracker.addPointerInputChange(change)
                        accum += dragAmount * direction
                        val crossed = abs(accum) > SWIPE_COMMIT_PX && canMove(accum)
                        if (crossed != armed) {
                            armed = crossed
                            if (crossed) haptics.threshold()
                        }
                        val target = rubberBand(accum * direction, reachPx)
                        scope.launch(start = CoroutineStart.UNDISPATCHED) { nudge.snapTo(target) }
                    },
                )
            } finally {
                if (nudge.value != 0f) settle(0f)
            }
        }
}
