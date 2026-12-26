package org.rustmath.ui.keyboard

import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.ui.ImageComposeScene
import androidx.compose.ui.Modifier
import androidx.compose.ui.geometry.Offset
import androidx.compose.ui.input.pointer.PointerEventType
import androidx.compose.ui.input.pointer.PointerType
import androidx.compose.ui.unit.Density
import kotlinx.coroutines.test.StandardTestDispatcher
import org.rustmath.editor.engine.EditorCommand
import kotlin.test.Test
import kotlin.test.assertEquals

class CursorTrackpadGestureTest {
    @Test
    fun horizontalDragKeepsMotionBeforeSlop() {
        val delta = Offset(15f, 0f)
        val single = drag(delta, 1)
        assertEquals(listOf<EditorCommand>(EditorCommand.MoveRight), single)
        assertEquals(single, drag(delta, 15))
    }

    @Test
    fun verticalDragKeepsMotionBeforeSlop() {
        val delta = Offset(0f, -23f)
        val single = drag(delta, 1)
        assertEquals(listOf<EditorCommand>(EditorCommand.MoveUp), single)
        assertEquals(single, drag(delta, 23))
    }

    private fun drag(delta: Offset, steps: Int): List<EditorCommand> {
        val commands = mutableListOf<EditorCommand>()
        val dispatcher = StandardTestDispatcher()
        val scene = ImageComposeScene(200, 50, Density(1f), coroutineContext = dispatcher) {
            CursorTrackpad("Cursor", { commands.add(it) }, Modifier.fillMaxWidth())
        }
        try {
            scene.render(nanoTime = 0L).close()
            dispatcher.scheduler.runCurrent()
            val start = Offset(60f, 35f)
            fun send(type: PointerEventType, point: Offset, ms: Long) =
                scene.sendPointerEvent(type, position = point, type = PointerType.Touch, timeMillis = ms)
            send(PointerEventType.Press, start, 100L)
            for (i in 1..steps) {
                send(PointerEventType.Move, start + delta * (i.toFloat() / steps), 100L + i * 120L / steps)
            }
            send(PointerEventType.Release, start + delta, 230L)
            return commands
        } finally {
            scene.close()
        }
    }
}
