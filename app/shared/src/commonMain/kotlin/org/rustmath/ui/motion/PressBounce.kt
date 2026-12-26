package org.rustmath.ui.motion

import androidx.compose.animation.core.Animatable
import androidx.compose.ui.Modifier
import androidx.compose.ui.graphics.drawscope.ContentDrawScope
import androidx.compose.ui.graphics.drawscope.scale
import androidx.compose.ui.input.pointer.PointerEvent
import androidx.compose.ui.input.pointer.PointerEventPass
import androidx.compose.ui.input.pointer.positionChangedIgnoreConsumed
import androidx.compose.ui.node.CompositionLocalConsumerModifierNode
import androidx.compose.ui.node.DrawModifierNode
import androidx.compose.ui.node.ModifierNodeElement
import androidx.compose.ui.node.ObserverModifierNode
import androidx.compose.ui.node.PointerInputModifierNode
import androidx.compose.ui.node.currentValueOf
import androidx.compose.ui.node.observeReads
import androidx.compose.ui.unit.IntSize
import kotlinx.coroutines.Job
import kotlinx.coroutines.awaitCancellation
import kotlinx.coroutines.launch
import kotlinx.coroutines.withTimeoutOrNull
import kotlin.time.TimeMark
import kotlin.time.TimeSource

/** Default press-in scale for compact controls (chips, buttons, icon targets). */
const val PRESS_SCALE_COMPACT: Float = 0.96f

/** Subtle press-in scale for full-width rows where a large shrink would feel heavy. */
const val PRESS_SCALE_ROW: Float = 0.985f

/**
 * Draw-phase press bounce: observes pointer events without consuming them, holds the pressed
 * state for at least [FluidMotion.PRESS_FEEDBACK_FLOOR_MS], and never recomposes or relayouts.
 * Hit-test geometry is unchanged because only the drawn content is scaled.
 */
fun Modifier.pressBounce(
    enabled: Boolean = true,
    pressedScale: Float = PRESS_SCALE_COMPACT,
): Modifier = this then PressBounceElement(enabled, pressedScale)

private data class PressBounceElement(
    val enabled: Boolean,
    val pressedScale: Float,
) : ModifierNodeElement<PressBounceNode>() {
    override fun create(): PressBounceNode = PressBounceNode(enabled, pressedScale)

    override fun update(node: PressBounceNode) {
        val wasEnabled = node.enabled
        node.enabled = enabled
        node.pressedScale = pressedScale
        if (wasEnabled && !enabled) node.cancelActivePress()
    }
}

private class PressBounceNode(
    var enabled: Boolean,
    var pressedScale: Float,
) : Modifier.Node(), PointerInputModifierNode, DrawModifierNode, CompositionLocalConsumerModifierNode, ObserverModifierNode {
    private val scale = Animatable(1f)
    private var pressMark: TimeMark? = null
    private var job: Job? = null
    private var pointerDown = false
    private var motionScale = 1f

    override fun onPointerEvent(pointerEvent: PointerEvent, pass: PointerEventPass, bounds: IntSize) {
        // Final pass sees whether an ancestor scroll consumed the gesture.
        if (pass != PointerEventPass.Final) return
        val anyDown = pointerEvent.changes.any { it.pressed }
        val scrolledAway = pointerEvent.changes.any { it.isConsumed && it.positionChangedIgnoreConsumed() }
        when {
            scrolledAway -> cancelActivePress()
            pointerDown && !anyDown -> release()
            // A move after scroll cancellation must not start another press.
            anyDown && !pointerDown && enabled && pointerEvent.changes.none { it.previousPressed } -> press()
        }
    }

    override fun onCancelPointerInput() {
        cancelActivePress()
    }

    override fun onReset() {
        resetState()
    }

    override fun onDetach() {
        resetState()
    }

    fun cancelActivePress() {
        if (pointerDown) release(cancelled = true)
    }

    private fun resetState() {
        pointerDown = false
        pressMark = null
        job?.cancel()
        job = null
        if (isAttached && scale.value != 1f) {
            coroutineScope.launch { scale.snapTo(1f) }
        }
    }

    override fun onAttach() {
        onObservedReadsChanged()
        if (motionScale > 0f && scale.value != 1f) {
            coroutineScope.launch { scale.snapTo(1f) }
        }
    }

    override fun onObservedReadsChanged() {
        observeReads { motionScale = currentValueOf(LocalMotionScale) }
        if (motionScale <= 0f) resetState()
    }

    private fun press() {
        if (!isAttached || motionScale <= 0f) return
        pointerDown = true
        pressMark = TimeSource.Monotonic.markNow()
        job?.cancel()
        job = coroutineScope.launch { scale.animateTo(pressedScale, FluidMotion.Snappy.float(motionScale)) }
    }

    private fun release(cancelled: Boolean = false) {
        pointerDown = false
        if (!isAttached) return
        val heldMs = pressMark?.elapsedNow()?.inWholeMilliseconds ?: FluidMotion.PRESS_FEEDBACK_FLOOR_MS
        val remainingFloor = FluidMotion.PRESS_FEEDBACK_FLOOR_MS - heldMs
        job?.cancel()
        job = coroutineScope.launch {
            if (!cancelled && remainingFloor > 0L) {
                withTimeoutOrNull(remainingFloor) {
                    scale.animateTo(pressedScale, FluidMotion.Snappy.float(motionScale))
                    awaitCancellation()
                }
            }
            scale.animateTo(1f, FluidMotion.Snappy.float(motionScale))
        }
    }

    override fun ContentDrawScope.draw() {
        val s = scale.value
        if (s >= 0.9999f) {
            drawContent()
        } else {
            scale(s) { this@draw.drawContent() }
        }
    }
}
