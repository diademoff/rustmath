package org.rustmath.ui.plot

import androidx.compose.animation.core.animate
import androidx.compose.runtime.Composable
import androidx.compose.runtime.LaunchedEffect
import androidx.compose.runtime.MutableState
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.remember
import androidx.compose.runtime.rememberCoroutineScope
import androidx.compose.runtime.rememberUpdatedState
import androidx.compose.runtime.setValue
import androidx.compose.ui.Modifier
import androidx.compose.ui.geometry.Offset
import androidx.compose.ui.input.key.Key
import androidx.compose.ui.input.key.KeyEventType
import androidx.compose.ui.input.key.key
import androidx.compose.ui.input.key.onKeyEvent
import androidx.compose.ui.input.key.type
import androidx.compose.ui.semantics.contentDescription
import androidx.compose.ui.semantics.semantics
import androidx.compose.ui.semantics.stateDescription
import androidx.compose.ui.unit.IntSize
import kotlinx.coroutines.CoroutineScope
import kotlinx.coroutines.Job
import kotlinx.coroutines.launch
import org.rustmath.model.PlotDataDto
import org.rustmath.ui.motion.FluidMotion
import org.rustmath.ui.motion.LocalMotionScale

@Composable
internal fun rememberPlotCamera(viewport: MutableState<PlotViewport>): PlotCamera {
    val scope = rememberCoroutineScope()
    val scale = LocalMotionScale.current
    val currentScale by rememberUpdatedState(scale)
    val camera = remember(scope, viewport) { PlotCamera(viewport, scope) { currentScale } }
    LaunchedEffect(camera, scale) {
        if (scale <= 0f) camera.finish()
    }
    return camera
}

/**
 * Buttons accumulate their target, even on rapid taps. A drag instead starts exactly at
 * the visible bounds. Only the displayed viewport is retained when the plot leaves composition.
 */
internal class PlotCamera(
    private val viewport: MutableState<PlotViewport>,
    private val scope: CoroutineScope,
    private val motionScale: () -> Float,
) {
    var size by mutableStateOf(IntSize.Zero)
    private var animation: Job? = null
    private var destination: PlotViewport? = null

    fun interrupt() {
        animation?.cancel()
        animation = null
        destination = null
    }

    fun finish() {
        destination?.let { viewport.value = it }
        interrupt()
    }

    fun animateTo(target: PlotViewport) {
        val start = viewport.value
        interrupt()
        if (start == target || motionScale() <= 0f) {
            viewport.value = target
            return
        }
        destination = target
        animation = scope.launch {
            animate(0f, 1f, animationSpec = FluidMotion.NavFade.float()) { progress, _ ->
                viewport.value = start.interpolate(target, progress)
            }
            viewport.value = target
            destination = null
        }
    }

    fun zoom(factor: Float, focus: Offset = Offset(size.width / 2f, size.height / 2f)) {
        val view = destination ?: viewport.value
        animateTo(view.zoom(factor, focus.x, focus.y, size.width.toFloat(), size.height.toFloat()))
    }

    fun move(dx: Float, dy: Float) {
        val view = destination ?: viewport.value
        val w = size.width.toFloat()
        val h = size.height.toFloat()
        animateTo(view.pan(-dx * w / 4, -dy * h / 4, w, h))
    }

    fun transform(origin: Offset, pan: Offset, zoom: Float, size: IntSize) {
        interrupt()
        viewport.value = viewport.value.transform(origin, pan, zoom, size)
    }

    fun controls(plot: PlotDataDto, description: String) = Modifier
        .semantics {
            contentDescription = description
            stateDescription = viewport.value.describe(plot, size)
        }
        .onKeyEvent { event ->
            if (event.type != KeyEventType.KeyDown) return@onKeyEvent false
            when (event.key) {
                Key.DirectionLeft -> move(-1f, 0f)
                Key.DirectionRight -> move(1f, 0f)
                Key.DirectionUp -> move(0f, -1f)
                Key.DirectionDown -> move(0f, 1f)
                else -> return@onKeyEvent false
            }
            true
        }
}

private fun PlotViewport.interpolate(target: PlotViewport, fraction: Float): PlotViewport {
    fun lerp(a: Float, b: Float) = a + (b - a) * fraction
    return PlotViewport(
        lerp(xMin, target.xMin), lerp(xMax, target.xMax),
        lerp(yMin, target.yMin), lerp(yMax, target.yMax),
        equalAspect,
    )
}
