package org.rustmath.ui.plot

import androidx.compose.foundation.gestures.awaitEachGesture
import androidx.compose.foundation.gestures.awaitFirstDown
import androidx.compose.foundation.gestures.calculateCentroid
import androidx.compose.foundation.gestures.calculatePan
import androidx.compose.foundation.gestures.calculateZoom
import androidx.compose.ui.Modifier
import androidx.compose.ui.geometry.Offset
import androidx.compose.ui.input.pointer.PointerEventPass
import androidx.compose.ui.input.pointer.PointerEventType
import androidx.compose.ui.input.pointer.PointerType
import androidx.compose.ui.input.pointer.isCtrlPressed
import androidx.compose.ui.input.pointer.isPrimaryPressed
import androidx.compose.ui.input.pointer.pointerInput
import androidx.compose.ui.layout.onSizeChanged

/** A single touch belongs to the surrounding list. Do not mix taps, pinch tails and scrolling. */
internal fun Modifier.plotGestures(camera: PlotCamera): Modifier = onSizeChanged { camera.size = it }
    .pointerInput(camera) {
        awaitEachGesture {
            val down = awaitFirstDown(requireUnconsumed = false, pass = PointerEventPass.Initial)
            val mouse = down.type == PointerType.Mouse
            if (mouse && !currentEvent.buttons.isPrimaryPressed) return@awaitEachGesture
            var captured = false
            var drag = Offset.Zero
            do {
                val event = awaitPointerEvent(PointerEventPass.Initial)
                val count = event.changes.count { it.pressed }
                val fingersChanged = event.changes.any { it.pressed != it.previousPressed }
                if (mouse) {
                    if (count == 1 && event.buttons.isPrimaryPressed) {
                        val change = event.changes.first()
                        val delta = change.position - change.previousPosition
                        drag += delta
                        if (!captured && drag.getDistance() > viewConfiguration.touchSlop) captured = true
                        if (captured) camera.transform(change.previousPosition, delta, 1f, size)
                    }
                } else if (count >= 2) {
                    if (!captured) camera.interrupt()
                    captured = true
                    // Changing pointer membership resets the baseline. This also handles 2 -> 1 -> 2.
                    if (!fingersChanged) {
                        camera.transform(event.calculateCentroid(useCurrent = false), event.calculatePan(), event.calculateZoom(), size)
                    }
                }
                // Once captured, consume the rest of the gesture, including the final release.
                if (captured) event.changes.forEach { it.consume() }
            } while (count != 0)
        }
    }
    .pointerInput(camera) {
        awaitPointerEventScope {
            while (true) {
                val event = awaitPointerEvent(PointerEventPass.Initial)
                if (event.type != PointerEventType.Scroll || !event.keyboardModifiers.isCtrlPressed) continue
                val change = event.changes.firstOrNull() ?: continue
                if (change.scrollDelta.y == 0f) continue
                camera.zoom(if (change.scrollDelta.y > 0) 1.25f else 0.8f, change.position)
                change.consume()
            }
        }
    }
