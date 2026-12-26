package org.rustmath.ui.motion

import androidx.compose.animation.core.CubicBezierEasing
import androidx.compose.animation.core.FiniteAnimationSpec
import androidx.compose.animation.core.Spring
import androidx.compose.animation.core.SpringSpec
import androidx.compose.animation.core.snap
import androidx.compose.animation.core.spring
import androidx.compose.animation.core.tween
import androidx.compose.runtime.Immutable
import androidx.compose.runtime.MonotonicFrameClock
import kotlin.math.abs
import kotlin.math.max
import kotlin.math.min
import kotlin.math.sign

/**
 * One calibrated spring: critically or near-critically damped so motion settles without a
 * sluggish tail while still inheriting velocity when interrupted.
 *
 * Platform frame clocks already apply the OS animator duration scale to every running
 * animation, so tokens only special-case a motion scale of `0` (reduced motion) by snapping.
 */
@Immutable
data class SpringToken(
    val dampingRatio: Float,
    val stiffness: Float,
    val visibilityThreshold: Float? = null,
) {
    /** Float spec with the token threshold (tuned for `0..1` progress values). */
    fun float(motionScale: Float = 1f): FiniteAnimationSpec<Float> =
        if (motionScale <= 0f) {
            snap()
        } else {
            spring(dampingRatio, stiffness, visibilityThreshold ?: Spring.DefaultDisplacementThreshold)
        }

    /** Typed spec (offsets, sizes, colors) with an optional type-specific [threshold]. */
    fun <T> spec(motionScale: Float = 1f, threshold: T? = null): FiniteAnimationSpec<T> =
        if (motionScale <= 0f) snap() else spring(dampingRatio, stiffness, threshold)
}

/** Unified motion vocabulary shared by every surface so the whole app moves as one world. */
object FluidMotion {
    val Sheet = SpringToken(dampingRatio = 0.92f, stiffness = 340f, visibilityThreshold = 0.0005f)
    val ExpandableSheet = SpringToken(dampingRatio = 0.94f, stiffness = 240f)
    val NavSlide = SpringToken(dampingRatio = 0.92f, stiffness = 420f)
    val NavFade = SpringToken(dampingRatio = 1.00f, stiffness = 480f)
    val FastEffect = SpringToken(dampingRatio = 1f, stiffness = 900f)
    val SlowEffect = SpringToken(dampingRatio = 1f, stiffness = 260f)
    val ErrorShake = SpringToken(dampingRatio = 0.28f, stiffness = 900f)
    const val CARET_HALF_CYCLE_MS = 480
    val HeaderChrome = SpringToken(dampingRatio = 0.90f, stiffness = 360f, visibilityThreshold = 0.001f)
    val Morph = SpringToken(dampingRatio = 0.88f, stiffness = 300f, visibilityThreshold = 0.0005f)
    val Snappy = SpringToken(dampingRatio = 0.82f, stiffness = 460f, visibilityThreshold = 0.001f)
    val PillLead = SpringToken(dampingRatio = 0.82f, stiffness = 700f)
    val PillTrail = SpringToken(dampingRatio = 0.82f, stiffness = 320f)
    val ContainerOpen = SpringToken(dampingRatio = 0.88f, stiffness = 150f)

    /** Gentle-start close so a slow first destination frame cannot swallow the shrink. */
    const val CLOSE_DURATION_MS: Int = 560
    val CloseEasing = CubicBezierEasing(0.40f, 0.00f, 0.10f, 1.00f)

    /** Minimum visible press-in time so quick taps inside scrolling lists still register. */
    const val PRESS_FEEDBACK_FLOOR_MS: Long = 70L

    /** Largest single frame step for glide-critical animations. */
    const val MAX_FRAME_DELTA_MS: Long = 25L

    fun <T> containerClose(motionScale: Float = 1f): FiniteAnimationSpec<T> =
        if (motionScale <= 0f) snap() else tween(CLOSE_DURATION_MS, easing = CloseEasing)
}

/**
 * Critically damped release spring whose angular frequency absorbs the flick velocity.
 * Velocity and distance must share units (px/s with px). Motion away from the target
 * falls back to [baseOmega].
 */
fun velocityMatchedSpring(
    towardVelocityPxPerSec: Float,
    remainingPx: Float,
    baseOmega: Float,
    maxOmega: Float,
): SpringSpec<Float> {
    val safeBase = if (baseOmega.isFinite()) baseOmega else 1f
    val safeMax = if (maxOmega.isFinite()) maxOmega else safeBase
    val lo = min(safeBase, safeMax).coerceAtLeast(0.01f)
    val hi = max(safeBase, safeMax).coerceAtLeast(lo)
    val safeVel = if (towardVelocityPxPerSec.isFinite()) towardVelocityPxPerSec.coerceAtLeast(0f) else 0f
    val safeRem = if (remainingPx.isFinite()) max(abs(remainingPx), 1f) else 1f
    val omega = (safeVel / safeRem).coerceIn(lo, hi)
    return SpringSpec(dampingRatio = 1f, stiffness = omega * omega)
}

/** Asymptotic hyperbolic resistance: displacement approaches but never reaches [reach]. */
fun rubberBand(over: Float, reach: Float): Float {
    if (over == 0f || reach <= 0f || over.isNaN()) return 0f
    val d = abs(over)
    return sign(over) * (1f - 1f / (d * 0.55f / reach + 1f)) * reach
}

/** Caps a single frame step so one busy frame slows a glide instead of teleporting it. */
fun clampFrameDeltaMs(rawMs: Long, maxMs: Long = FluidMotion.MAX_FRAME_DELTA_MS): Long =
    rawMs.coerceIn(0L, maxMs.coerceAtLeast(0L))

/**
 * Frame clock wrapper that advances animation time by at most [maxDeltaMs] per frame.
 * Run glide-critical animations inside `withContext(CappedFrameClock(base))`.
 */
class CappedFrameClock(
    private val base: MonotonicFrameClock,
    private val maxDeltaMs: Long = FluidMotion.MAX_FRAME_DELTA_MS,
) : MonotonicFrameClock {
    private var lastRealNanos = Long.MIN_VALUE
    private var virtualNanos = 0L

    override suspend fun <R> withFrameNanos(onFrame: (frameTimeNanos: Long) -> R): R =
        base.withFrameNanos { realNanos ->
            virtualNanos = if (lastRealNanos == Long.MIN_VALUE) {
                realNanos
            } else {
                // Nanosecond clamp keeps sub-millisecond precision at 90/120 Hz.
                virtualNanos + (realNanos - lastRealNanos).coerceIn(0L, maxDeltaMs.coerceAtLeast(0L) * NANOS_PER_MS)
            }
            lastRealNanos = realNanos
            onFrame(virtualNanos)
        }

    private companion object {
        const val NANOS_PER_MS = 1_000_000L
    }
}
