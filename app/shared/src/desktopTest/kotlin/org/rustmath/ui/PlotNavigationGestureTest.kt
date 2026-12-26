package org.rustmath.ui

import androidx.compose.foundation.layout.Spacer
import androidx.compose.foundation.layout.height
import androidx.compose.foundation.lazy.LazyColumn
import androidx.compose.foundation.lazy.LazyListState
import androidx.compose.runtime.CompositionLocalProvider
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableFloatStateOf
import androidx.compose.runtime.mutableIntStateOf
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.setValue
import androidx.compose.runtime.snapshots.Snapshot
import androidx.compose.ui.ImageComposeScene
import androidx.compose.ui.Modifier
import androidx.compose.ui.geometry.Offset
import androidx.compose.ui.input.pointer.PointerEventType
import androidx.compose.ui.unit.Density
import androidx.compose.ui.unit.dp
import kotlinx.coroutines.ExperimentalCoroutinesApi
import kotlinx.coroutines.test.StandardTestDispatcher
import kotlinx.coroutines.test.TestCoroutineScheduler
import org.rustmath.model.PlotDataDto
import org.rustmath.model.PlotMarkerDto
import org.rustmath.model.PlotParamSnapshotDto
import org.rustmath.ui.motion.LocalMotionScale
import org.rustmath.ui.plot.PlotCanvas
import org.rustmath.ui.plot.PlotViewport
import org.rustmath.ui.screens.steps.ActiveSpineTarget
import org.rustmath.ui.screens.steps.WalkScrollEffect
import org.rustmath.ui.theme.RustMathTheme
import org.rustmath.ui.theme.ThemeMode
import kotlin.test.Test
import kotlin.test.assertEquals

@OptIn(ExperimentalCoroutinesApi::class)
class PlotNavigationGestureTest {
    private val clock = TestCoroutineScheduler()

    private fun ImageComposeScene.frames(count: Int = 3) {
        repeat(count) {
            Snapshot.sendApplyNotifications()
            clock.advanceTimeBy(16L)
            clock.runCurrent()
            render(nanoTime = clock.currentTime * 1_000_000L)
        }
    }

    @Test
    fun delayedTapCannotSelectAReplacementMarker() {
        fun snapshot(i: Int) = PlotParamSnapshotDto("a = $i", markers = listOf(PlotMarkerDto(stepIndex = i)))
        var current by mutableStateOf(snapshot(0))
        val opened = mutableListOf<Int>()
        val viewport = mutableStateOf(PlotViewport(-2f, 2f, -2f, 2f, false))
        val scene = ImageComposeScene(400, 248, Density(1f), coroutineContext = StandardTestDispatcher(clock)) {
            RustMathTheme(ThemeMode.LIGHT) {
                PlotCanvas(PlotDataDto(), current, null, viewport, {}, { opened.add(it) }, Modifier)
            }
        }
        fun tap() {
            val point = Offset(200f, 124f)
            scene.sendPointerEvent(PointerEventType.Press, position = point, timeMillis = clock.currentTime)
            scene.frames(1)
            scene.sendPointerEvent(PointerEventType.Release, position = point, timeMillis = clock.currentTime)
            scene.frames(1)
        }
        try {
            scene.frames()
            tap()
            current = snapshot(1)
            scene.frames(30)
            assertEquals(emptyList(), opened)
            tap()
            scene.frames(30)
            assertEquals(listOf(1), opened)
            tap()
            viewport.value = PlotViewport(-1f, 1f, -1f, 1f, false)
            scene.frames(30)
            assertEquals(listOf(1), opened)
            tap()
            current = current.copy(paramValueLabel = "a = 2")
            scene.frames(30)
            assertEquals(listOf(1), opened, "Two snapshots can share the same marker")
        } finally {
            scene.close()
        }
    }

    @Test
    fun motionChangesDoNotRepeatCompletedGuideNavigation() {
        val list = LazyListState()
        var motion by mutableFloatStateOf(0f)
        var request by mutableIntStateOf(1)
        var plotRequest by mutableIntStateOf(0)
        val scene = ImageComposeScene(360, 240, Density(1f), coroutineContext = StandardTestDispatcher(clock)) {
            CompositionLocalProvider(LocalMotionScale provides motion) {
                WalkScrollEffect(list, ActiveSpineTarget.Step(15), request, 0, 49, 48.dp, plotRequest)
                LazyColumn(state = list) { items(80) { Spacer(Modifier.height(60.dp)) } }
            }
        }
        try {
            scene.frames()
            val initial = list.firstVisibleItemIndex
            assertEquals(14, initial)
            list.requestScrollToItem(30)
            scene.frames()
            assertEquals(30, list.firstVisibleItemIndex)
            motion = 1f
            scene.frames(3)
            motion = 0f
            scene.frames()
            assertEquals(30, list.firstVisibleItemIndex)
            request++
            scene.frames()
            assertEquals(initial, list.firstVisibleItemIndex)
            motion = 1f
            request = 0
            plotRequest++
            scene.frames(3)
            motion = 0f
            scene.frames()
            assertEquals(50, list.firstVisibleItemIndex, "Reducing motion finishes the pending plot scroll")
            list.requestScrollToItem(30)
            scene.frames()
            motion = 1f
            scene.frames(30)
            assertEquals(30, list.firstVisibleItemIndex)
        } finally {
            scene.close()
        }
    }
}
