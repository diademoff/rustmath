// Material3 1.9.0 keeps the motion overload internal. Remove this bridge when the API is public.
@file:Suppress("INVISIBLE_REFERENCE", "INVISIBLE_MEMBER")

package org.rustmath.ui.motion

import androidx.compose.animation.core.FiniteAnimationSpec
import androidx.compose.animation.core.snap
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.MotionScheme
import androidx.compose.runtime.Composable

private object FluidMotionScheme : MotionScheme {
    override fun <T> defaultSpatialSpec(): FiniteAnimationSpec<T> = FluidMotion.NavSlide.spec()
    override fun <T> fastSpatialSpec(): FiniteAnimationSpec<T> = FluidMotion.PillLead.spec()
    override fun <T> slowSpatialSpec(): FiniteAnimationSpec<T> = FluidMotion.Sheet.spec()
    override fun <T> defaultEffectsSpec(): FiniteAnimationSpec<T> = FluidMotion.NavFade.spec()
    override fun <T> fastEffectsSpec(): FiniteAnimationSpec<T> = FluidMotion.FastEffect.spec()
    override fun <T> slowEffectsSpec(): FiniteAnimationSpec<T> = FluidMotion.SlowEffect.spec()
}

private object ReducedMotionScheme : MotionScheme {
    override fun <T> defaultSpatialSpec(): FiniteAnimationSpec<T> = snap()
    override fun <T> fastSpatialSpec(): FiniteAnimationSpec<T> = snap()
    override fun <T> slowSpatialSpec(): FiniteAnimationSpec<T> = snap()
    override fun <T> defaultEffectsSpec(): FiniteAnimationSpec<T> = snap()
    override fun <T> fastEffectsSpec(): FiniteAnimationSpec<T> = snap()
    override fun <T> slowEffectsSpec(): FiniteAnimationSpec<T> = snap()
}

@Composable
internal fun ProvideMaterialMotion(reduced: Boolean, content: @Composable () -> Unit) {
    // Keep a single composition path when toggling the preference inside an open settings sheet.
    MaterialTheme(
        motionScheme = if (reduced) ReducedMotionScheme else FluidMotionScheme,
        content = content,
    )
}
