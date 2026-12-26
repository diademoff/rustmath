@file:Suppress("INVISIBLE_REFERENCE", "INVISIBLE_MEMBER")

package org.rustmath.ui.glass

import androidx.compose.animation.core.SnapSpec
import androidx.compose.foundation.layout.Spacer
import androidx.compose.foundation.layout.height
import androidx.compose.material3.ExperimentalMaterial3Api
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.SheetState
import androidx.compose.material3.SheetValue
import androidx.compose.material3.rememberModalBottomSheetState
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.remember
import androidx.compose.runtime.rememberCoroutineScope
import androidx.compose.runtime.setValue
import androidx.compose.runtime.snapshots.Snapshot
import androidx.compose.ui.ImageComposeScene
import androidx.compose.ui.Modifier
import androidx.compose.ui.graphics.luminance
import androidx.compose.ui.graphics.toComposeImageBitmap
import androidx.compose.ui.graphics.toPixelMap
import androidx.compose.ui.unit.Density
import androidx.compose.ui.unit.dp
import kotlinx.coroutines.CoroutineScope
import kotlinx.coroutines.launch
import org.rustmath.ui.motion.LocalMotionScale
import org.rustmath.ui.motion.ProvideFluidMotion
import org.rustmath.ui.theme.RustMathTheme
import org.rustmath.ui.theme.ThemeMode
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

@OptIn(ExperimentalMaterial3Api::class)
class FluidModalBottomSheetTest {
    @Test
    fun togglingMotionPreservesThemeAndRememberedContent() {
        var scale by mutableStateOf(1f)
        var marker: Any? = null
        var snapped = emptyList<Boolean>()
        val scene = ImageComposeScene(320, 400, Density(1f)) {
            RustMathTheme(ThemeMode.DARK) {
                val colors = MaterialTheme.colorScheme
                val shapes = MaterialTheme.shapes
                val typography = MaterialTheme.typography
                ProvideFluidMotion(userMotionScale = scale) {
                    assertEquals(scale, LocalMotionScale.current)
                    assertSame(colors, MaterialTheme.colorScheme)
                    assertSame(shapes, MaterialTheme.shapes)
                    assertSame(typography, MaterialTheme.typography)
                    marker = remember { Any() }
                    snapped = with(MaterialTheme.motionScheme) {
                        listOf(
                            defaultSpatialSpec<Float>(), fastSpatialSpec<Float>(), slowSpatialSpec<Float>(),
                            defaultEffectsSpec<Float>(), fastEffectsSpec<Float>(), slowEffectsSpec<Float>(),
                        ).map { it is SnapSpec<*> }
                    }
                }
            }
        }
        try {
            scene.render(nanoTime = 0L).close()
            val initial = assertNotNull(marker)
            assertEquals(List(6) { false }, snapped)
            scale = 0f
            Snapshot.sendApplyNotifications()
            scene.render(nanoTime = 16_000_000L).close()
            assertEquals(List(6) { true }, snapped)
            assertSame(initial, marker)
            scale = 1f
            Snapshot.sendApplyNotifications()
            scene.render(nanoTime = 32_000_000L).close()
            assertEquals(List(6) { false }, snapped)
            assertSame(initial, marker)
        } finally {
            scene.close()
        }
    }

    @Test
    fun reducedSheetShowsAndHidesWithinAFewFramesAndDrawsItsRim() {
        lateinit var state: SheetState
        lateinit var scope: CoroutineScope
        val scene = ImageComposeScene(320, 400, Density(1f)) {
            RustMathTheme(ThemeMode.LIGHT) {
                ProvideFluidMotion(userMotionScale = 0f) {
                    scope = rememberCoroutineScope()
                    state = rememberModalBottomSheetState(skipPartiallyExpanded = true)
                    FluidModalBottomSheet(onDismissRequest = {}, sheetState = state) {
                        Spacer(Modifier.height(100.dp))
                    }
                }
            }
        }
        try {
            // Advance composition and dialog layout, but not enough time for a normal spring.
            repeat(6) { scene.render(nanoTime = it * 1_000_000L).close() }
            assertEquals(SheetValue.Expanded, state.currentValue)
            scene.render(nanoTime = 6_000_000L).use { image ->
                val pixels = image.toComposeImageBitmap().toPixelMap()
                assertTrue(pixels[0, 350].luminance() < pixels[3, 350].luminance())
                assertEquals(pixels[3, 350], pixels[160, 350])
            }
            scope.launch { state.hide() }
            repeat(6) { scene.render(nanoTime = (7 + it) * 1_000_000L).close() }
            assertEquals(SheetValue.Hidden, state.currentValue)
        } finally {
            scene.close()
        }
    }
}
