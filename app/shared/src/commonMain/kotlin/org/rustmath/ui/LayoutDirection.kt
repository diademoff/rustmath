package org.rustmath.ui

import androidx.compose.foundation.ScrollState
import androidx.compose.foundation.horizontalScroll
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.rememberScrollState
import androidx.compose.runtime.Composable
import androidx.compose.runtime.CompositionLocalProvider
import androidx.compose.ui.Modifier
import androidx.compose.ui.graphics.TransformOrigin
import androidx.compose.ui.layout.layout
import androidx.compose.ui.platform.LocalLayoutDirection
import androidx.compose.ui.unit.LayoutDirection
import org.rustmath.model.LocaleDto
import org.rustmath.ui.glass.conditionalEdgeFade
import org.rustmath.ui.math.LocalFormulaLocale

@Composable
internal fun ProvideAppLocale(locale: LocaleDto, content: @Composable () -> Unit) {
    val direction = if (locale == LocaleDto.AR) LayoutDirection.Rtl else LayoutDirection.Ltr
    CompositionLocalProvider(
        LocalFormulaLocale provides locale,
        LocalLayoutDirection provides direction,
        content = content,
    )
}

@Composable
internal fun MathLayout(content: @Composable () -> Unit) {
    CompositionLocalProvider(LocalLayoutDirection provides LayoutDirection.Ltr, content = content)
}

// Scope the scroll origin as well as the formula so long equations start at the left.
@Composable
internal fun MathScroll(
    modifier: Modifier = Modifier,
    state: ScrollState = rememberScrollState(),
    content: @Composable () -> Unit,
) = MathLayout {
    Box(modifier.scrollableMath(state)) { content() }
}

/** Read scroll boundaries in draw, after the scaling viewport has measured the formula. */
internal fun Modifier.scrollableMath(state: ScrollState): Modifier =
    fitMath().overflowScroll(state)

internal fun Modifier.overflowScroll(state: ScrollState): Modifier =
    conditionalEdgeFade(
        canScrollStart = { state.canScrollBackward },
        canScrollEnd = { state.canScrollForward },
    ).horizontalScroll(state)

// Give the scroll viewport up to a third more room, then scale it back to the card.
// Beyond that, preserve legibility and let the user scroll the remaining distance.
internal fun Modifier.fitMath() = layout { measurable, constraints ->
    val width = constraints.maxWidth
    val limit = if (constraints.hasBoundedWidth) width + width / 3 else width
    val child = measurable.measure(constraints.copy(maxWidth = limit))
    // Intrinsic-height step rows need the full line height even during width estimation.
    layout(child.width.coerceAtMost(width), child.height) {
        if (child.width <= width) {
            child.place(0, 0)
        } else {
            val scale = width.toFloat() / child.width
            child.placeWithLayer(0, 0) {
                transformOrigin = TransformOrigin(0f, 0.5f)
                scaleX = scale
                scaleY = scale
            }
        }
    }
}
