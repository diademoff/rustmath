package org.rustmath.ui.motion

import androidx.compose.runtime.CompositionLocalProvider
import androidx.compose.runtime.State
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableFloatStateOf
import androidx.compose.runtime.mutableIntStateOf
import androidx.compose.runtime.setValue
import androidx.compose.runtime.snapshots.Snapshot
import androidx.compose.ui.ImageComposeScene
import androidx.compose.ui.unit.Density
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class ReducedMotionTest {
    @Test
    fun disablingMotionFinishesInFlightSpringsAndKeepsTheNextSelectionInstant() {
        var target by mutableIntStateOf(0)
        var scale by mutableFloatStateOf(1f)
        lateinit var progress: State<Float>
        lateinit var explicit: State<Float>
        lateinit var pill: ElasticPillState
        val scene = ImageComposeScene(160, 80, Density(1f)) {
            CompositionLocalProvider(LocalMotionScale provides scale) {
                progress = lazyAnimateFloatAsState(target.toFloat())
                explicit = lazyAnimateFloatAsState(target.toFloat(), FluidMotion.Morph.float())
                pill = rememberElasticPill(target)
            }
        }
        fun frame(ms: Long) {
            Snapshot.sendApplyNotifications()
            scene.render(nanoTime = ms * 1_000_000L).close()
        }
        fun checkTarget() {
            assertEquals(target.toFloat(), progress.value, "row progress")
            assertEquals(target.toFloat(), explicit.value, "explicit spec")
            assertEquals(target.toFloat(), pill.start, "trailing edge")
            assertEquals(target.toFloat(), pill.end, "leading edge")
        }
        try {
            frame(0)
            target = 3
            frame(16)
            frame(32)
            frame(48)
            assertTrue(progress.value in 0.001f..2.99f)
            assertTrue(pill.end > pill.start)
            scale = 0f
            frame(49)
            checkTarget()
            target = 1
            frame(50)
            checkTarget()
            scale = 1f
            frame(100)
            checkTarget()
            frame(500)
            checkTarget()
        } finally {
            scene.close()
        }
    }
}
