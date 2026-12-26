package org.rustmath.ui.motion

import androidx.compose.animation.core.Animatable
import androidx.compose.runtime.Composable
import androidx.compose.runtime.MonotonicFrameClock
import androidx.compose.runtime.SideEffect
import androidx.compose.runtime.Stable
import androidx.compose.runtime.remember
import androidx.compose.runtime.rememberCoroutineScope
import androidx.compose.ui.Modifier
import androidx.compose.ui.graphics.CompositingStrategy
import androidx.compose.ui.graphics.graphicsLayer
import kotlinx.coroutines.CoroutineStart
import kotlinx.coroutines.Job
import kotlinx.coroutines.coroutineScope
import kotlinx.coroutines.launch
import kotlinx.coroutines.withContext
import kotlin.math.max
import kotlin.math.min

/**
 * Dual-spring selection pill: the leading edge outruns the trailing edge so the pill stretches
 * organically toward the new index and then contracts. Edges are expressed in index units and
 * should be read only in draw/layout lambdas.
 */
@Stable
class ElasticPillState internal constructor(initialIndex: Int) {
    private val startEdge = Animatable(initialIndex.toFloat())
    private val endEdge = Animatable(initialIndex.toFloat())
    internal var targetIndex: Int = initialIndex
    internal var activeJob: Job? = null

    /** Leftmost edge (index units). */
    val start: Float get() = min(startEdge.value, endEdge.value)

    /** Rightmost edge (index units). */
    val end: Float get() = max(startEdge.value, endEdge.value)

    internal suspend fun animateTo(index: Int, forward: Boolean, motionScale: Float) {
        val target = index.toFloat()
        if (motionScale <= 0f) {
            startEdge.snapTo(target)
            endEdge.snapTo(target)
            return
        }
        val startToken = if (forward) FluidMotion.PillTrail else FluidMotion.PillLead
        val endToken = if (forward) FluidMotion.PillLead else FluidMotion.PillTrail
        coroutineScope {
            launch { startEdge.animateTo(target, startToken.float(motionScale)) }
            launch { endEdge.animateTo(target, endToken.float(motionScale)) }
        }
    }
}

/** Remembers an [ElasticPillState] that animates only when [selectedIndex] changes. */
@Composable
fun rememberElasticPill(selectedIndex: Int, animate: Boolean = true): ElasticPillState {
    val motionScale = LocalMotionScale.current
    if (motionScale <= 0f) return remember(selectedIndex) { ElasticPillState(selectedIndex) }
    val state = remember { ElasticPillState(selectedIndex) }
    val scope = rememberCoroutineScope()
    SideEffect {
        val previous = state.targetIndex
        if (previous != selectedIndex) {
            state.targetIndex = selectedIndex
            // Cancel any in-flight transition first so queued child coroutines cannot overwrite a snap.
            state.activeJob?.cancel()
            val effectiveScale = if (animate) motionScale else 0f
            state.activeJob = scope.launch(start = CoroutineStart.UNDISPATCHED) {
                val base = coroutineContext[MonotonicFrameClock]
                // Glide protection: a heavy page mount slows the pill instead of teleporting it.
                if (base != null && effectiveScale > 0f) {
                    withContext(CappedFrameClock(base)) {
                        state.animateTo(selectedIndex, selectedIndex > previous, effectiveScale)
                    }
                } else {
                    state.animateTo(selectedIndex, selectedIndex > previous, effectiveScale)
                }
            }
        }
    }
    return state
}

/**
 * Caches the receding background in one offscreen texture only while an overlay is
 * mid-transition, returning to [CompositingStrategy.Auto] at rest.
 */
fun Modifier.recedeWhileTransitioning(inTransition: () -> Boolean): Modifier = graphicsLayer {
    compositingStrategy = if (inTransition()) CompositingStrategy.Offscreen else CompositingStrategy.Auto
}
