package org.rustmath.ui

import androidx.compose.foundation.layout.Spacer
import androidx.compose.foundation.layout.height
import androidx.compose.foundation.lazy.LazyColumn
import androidx.compose.foundation.lazy.LazyListState
import androidx.compose.runtime.CompositionLocalProvider
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableFloatStateOf
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.setValue
import androidx.compose.runtime.snapshots.Snapshot
import androidx.compose.ui.ExperimentalComposeUiApi
import androidx.compose.ui.ImageComposeScene
import androidx.compose.ui.InternalComposeUiApi
import androidx.compose.ui.Modifier
import androidx.compose.ui.geometry.Offset
import androidx.compose.ui.input.pointer.PointerEventType
import androidx.compose.ui.input.pointer.PointerId
import androidx.compose.ui.input.pointer.PointerType
import androidx.compose.ui.scene.ComposeScenePointer
import androidx.compose.ui.unit.Density
import androidx.compose.ui.unit.dp
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue
import org.rustmath.model.PlotDataDto
import org.rustmath.ui.motion.LocalMotionScale
import org.rustmath.ui.plot.PlotCamera
import org.rustmath.ui.plot.PlotCanvas
import org.rustmath.ui.plot.PlotViewport
import org.rustmath.ui.plot.rememberPlotCamera
import org.rustmath.ui.theme.RustMathTheme
import org.rustmath.ui.theme.ThemeMode

@OptIn(InternalComposeUiApi::class, ExperimentalComposeUiApi::class)
class PlotTouchTest {
    private val plot = PlotDataDto()
    private val initial = PlotViewport.fromPlot(plot)
    private val viewport = mutableStateOf(initial)
    private val list = LazyListState()
    private var time = 0L

    private fun scene() = ImageComposeScene(400, 320, Density(1f)) {
        RustMathTheme(ThemeMode.LIGHT) {
            LazyColumn(state = list) {
                item { PlotCanvas(plot, null, null, viewport, {}, null, Modifier) }
                item { Spacer(Modifier.height(800.dp)) }
            }
        }
    }

    private fun withScene(test: (ImageComposeScene) -> Unit) {
        val scene = scene()
        try {
            test(scene)
        } finally {
            scene.close()
        }
    }

    private fun ImageComposeScene.frame() {
        Snapshot.sendApplyNotifications()
        time += 16L
        render(time * 1_000_000L).close()
    }

    private fun ImageComposeScene.touch(type: PointerEventType, vararg points: ComposeScenePointer) {
        sendPointerEvent(type, pointers = points.toList(), timeMillis = time)
        frame()
    }

    private fun first(y: Float, down: Boolean = true) =
        ComposeScenePointer(PointerId(1L), Offset(160f, y), down, PointerType.Touch)

    private fun second(x: Float, down: Boolean = true) =
        ComposeScenePointer(PointerId(2L), Offset(x, 120f), down, PointerType.Touch)

    @Test
    fun oneFingerScrollsThePageWithoutMovingTheGraph() {
        withScene {
            it.frame()
            it.touch(PointerEventType.Press, first(210f))
            for (y in 190 downTo 50 step 20) it.touch(PointerEventType.Move, first(y.toFloat()))
            it.touch(PointerEventType.Release, first(50f, false))
            assertTrue(list.firstVisibleItemScrollOffset > 50, "List offset = ${list.firstVisibleItemScrollOffset}")
            assertEquals(initial, viewport.value)
        }
    }

    @Test
    fun pinchDoesNotJumpOrLeakIntoTheListWhenFingersChange() {
        withScene {
            it.frame()
            it.touch(PointerEventType.Press, first(120f))
            it.touch(PointerEventType.Press, first(120f), second(240f))
            assertEquals(initial, viewport.value)
            it.touch(PointerEventType.Move, first(120f), second(270f))
            it.touch(PointerEventType.Move, first(120f), second(310f))
            val zoomed = viewport.value
            assertTrue(zoomed.xSpan < initial.xSpan)
            it.touch(PointerEventType.Release, first(120f), second(310f, false))
            it.touch(PointerEventType.Move, first(60f))
            assertEquals(zoomed, viewport.value)
            it.touch(PointerEventType.Press, first(60f), second(220f))
            assertEquals(zoomed, viewport.value)
            it.touch(PointerEventType.Release, first(60f), second(220f, false))
            it.touch(PointerEventType.Release, first(60f, false))
            assertEquals(0, list.firstVisibleItemScrollOffset)
        }
    }

    @Test
    fun primaryMouseDragStillPansThePlot() {
        withScene {
            it.frame()
            fun move(type: PointerEventType, x: Float) {
                it.sendPointerEvent(type, position = Offset(x, 100f), type = PointerType.Mouse, timeMillis = time)
                it.frame()
            }
            move(PointerEventType.Press, 50f)
            move(PointerEventType.Move, 110f)
            move(PointerEventType.Move, 200f)
            move(PointerEventType.Release, 200f)
            assertTrue(viewport.value.xMin < initial.xMin)
            assertEquals(initial.yMin, viewport.value.yMin)
            assertEquals(0, list.firstVisibleItemScrollOffset)
        }
    }

    @Test
    fun buttonsAccumulateAndDraggingInterruptsTheReset() {
        lateinit var camera: PlotCamera
        var motion by mutableFloatStateOf(1f)
        val ui = ImageComposeScene(400, 320, Density(1f)) {
            CompositionLocalProvider(LocalMotionScale provides motion) {
                camera = rememberPlotCamera(viewport)
                PlotCanvas(plot, null, null, viewport, {}, null, Modifier, camera)
            }
        }
        try {
            ui.frame()
            camera.zoom(0.8f)
            camera.zoom(0.8f)
            repeat(5) { ui.frame() }
            val partial = viewport.value.xSpan
            val target = initial.xSpan * 0.64f
            assertTrue(partial < initial.xSpan && partial > target, "Unexpected zoom $partial")
            repeat(90) { ui.frame() }
            assertEquals(target, viewport.value.xSpan, 0.001f)
            camera.animateTo(initial)
            repeat(5) { ui.frame() }
            camera.transform(Offset(10f, 10f), Offset(50f, 0f), 1f, camera.size)
            val dragged = viewport.value
            repeat(60) { ui.frame() }
            assertEquals(dragged, viewport.value)
            camera.animateTo(initial)
            motion = 0f
            repeat(3) { ui.frame() }
            assertEquals(initial, viewport.value)
            camera.zoom(0.8f)
            assertEquals(initial.xSpan * 0.8f, viewport.value.xSpan, 0.001f)
        } finally {
            ui.close()
        }
    }
}
