package org.rustmath.ui.math

import androidx.compose.ui.Modifier
import androidx.compose.ui.draw.drawWithCache
import androidx.compose.ui.geometry.CornerRadius
import androidx.compose.ui.geometry.Offset
import androidx.compose.ui.geometry.Size
import androidx.compose.ui.graphics.PathEffect
import androidx.compose.ui.unit.dp
import org.rustmath.model.DiffRoleDto
import org.rustmath.ui.theme.FluidSemanticColors
import org.rustmath.ui.theme.FluidTone

internal fun FluidSemanticColors.highlight(role: DiffRoleDto): FluidTone? = when (role) {
    DiffRoleDto.ADDED -> added
    DiffRoleDto.REMOVED, DiffRoleDto.CANCELLED -> removed
    DiffRoleDto.CHANGED -> changed
    DiffRoleDto.SUBSTITUTED -> substituted
    DiffRoleDto.CONTEXT -> null
}

/** Distinct marks survive monochrome rendering. They do not affect math spacing or baselines. */
internal fun Modifier.formulaHighlight(role: DiffRoleDto, tone: FluidTone) = drawWithCache {
    val inset = 1.dp.toPx()
    val stroke = 1.4.dp.toPx()
    val lineY = size.height - stroke / 2f
    val dash = if (role == DiffRoleDto.CHANGED) {
        PathEffect.dashPathEffect(floatArrayOf(2f * stroke, stroke))
    } else null
    val backgroundSize = Size(size.width + 2f * inset, size.height)
    val corner = CornerRadius(4.dp.toPx())
    onDrawWithContent {
        drawRoundRect(tone.container, Offset(-inset, 0f), backgroundSize, corner)
        drawContent()
        when (role) {
            DiffRoleDto.ADDED, DiffRoleDto.CHANGED -> drawLine(
                tone.ink, Offset(0f, lineY), Offset(size.width, lineY), stroke, pathEffect = dash,
            )
            DiffRoleDto.REMOVED -> drawLine(
                tone.ink, Offset(0f, center.y), Offset(size.width, center.y), stroke,
            )
            DiffRoleDto.CANCELLED -> drawLine(
                tone.ink, Offset(0f, size.height), Offset(size.width, 0f), stroke,
            )
            DiffRoleDto.SUBSTITUTED -> {
                drawCircle(tone.ink, stroke, Offset(stroke, lineY - stroke))
                drawCircle(tone.ink, stroke, Offset(size.width - stroke, lineY - stroke))
            }
            DiffRoleDto.CONTEXT -> Unit
        }
    }
}
