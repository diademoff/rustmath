package org.rustmath.ui.components

import androidx.compose.foundation.layout.padding
import androidx.compose.ui.Modifier
import androidx.compose.ui.draw.drawBehind
import androidx.compose.ui.geometry.Offset
import androidx.compose.ui.geometry.Size
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.unit.LayoutDirection
import org.rustmath.ui.theme.FluidSize

/** Match the final measured height, including wrapped math. Intrinsics can omit the last line. */
internal fun Modifier.leadingAccent(color: () -> Color): Modifier = drawBehind {
    val width = FluidSize.AccentBar.toPx()
    val start = if (layoutDirection == LayoutDirection.Rtl) size.width - width else 0f
    drawRect(color(), Offset(start, 0f), Size(width, size.height))
}.padding(start = FluidSize.AccentBar)
