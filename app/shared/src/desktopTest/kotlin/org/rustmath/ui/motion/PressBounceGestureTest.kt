package org.rustmath.ui.motion

import androidx.compose.foundation.background
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.fillMaxSize
import androidx.compose.ui.ImageComposeScene
import androidx.compose.ui.Modifier
import androidx.compose.ui.geometry.Offset
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.graphics.toComposeImageBitmap
import androidx.compose.ui.graphics.toPixelMap
import androidx.compose.ui.input.pointer.PointerEventType
import androidx.compose.ui.input.pointer.PointerType
import androidx.compose.ui.input.pointer.pointerInput
import androidx.compose.ui.unit.Density
import kotlinx.coroutines.ExperimentalCoroutinesApi
import kotlinx.coroutines.test.StandardTestDispatcher
import kotlinx.coroutines.test.TestCoroutineScheduler
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

@OptIn(ExperimentalCoroutinesApi::class)
class PressBounceGestureTest {
    @Test
    fun consumedScrollRestoresScaleBeforeUpAndDoesNotRepress() {
        val clock = TestCoroutineScheduler()
        var consumed = false
        val scene = ImageComposeScene(100, 100, Density(1f), coroutineContext = StandardTestDispatcher(clock)) {
            Box(Modifier.fillMaxSize().background(Color.Black).pointerInput(Unit) {
                awaitPointerEventScope {
                    while (true) {
                        val event = awaitPointerEvent()
                        if (!consumed && event.type == PointerEventType.Move && event.changes.first().pressed) {
                            event.changes.first().consume()
                            consumed = true
                        }
                    }
                }
            }) {
                Box(Modifier.fillMaxSize().pressBounce(pressedScale = 0.8f).background(Color.White))
            }
        }
        fun send(type: PointerEventType, y: Float) {
            scene.sendPointerEvent(type, position = Offset(50f, y), type = PointerType.Touch, timeMillis = clock.currentTime)
            clock.runCurrent()
        }
        // A 0.8 scale uncovers the black background at x=5. Advance both the timeout and frame clocks.
        fun settledEdge(): Color {
            repeat(40) {
                clock.advanceTimeBy(16L)
                clock.runCurrent()
                scene.render(nanoTime = clock.currentTime * 1_000_000L).close()
            }
            return scene.render(nanoTime = clock.currentTime * 1_000_000L).use {
                it.toComposeImageBitmap().toPixelMap()[5, 50]
            }
        }
        try {
            scene.render(nanoTime = 0L).close()
            clock.runCurrent()
            send(PointerEventType.Press, 60f)
            assertEquals(Color.Black, settledEdge(), "Press must visibly shrink the row")
            send(PointerEventType.Move, 35f)
            assertTrue(consumed)
            assertEquals(Color.White, settledEdge(), "Scroll must cancel the press before pointer up")
            send(PointerEventType.Move, 34f)
            assertEquals(Color.White, settledEdge(), "A later move must not restart the same press")
            send(PointerEventType.Release, 34f)
        } finally {
            scene.close()
        }
    }
}
