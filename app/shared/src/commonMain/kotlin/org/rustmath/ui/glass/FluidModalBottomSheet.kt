package org.rustmath.ui.glass

import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.ColumnScope
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.material3.ExperimentalMaterial3Api
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.ModalBottomSheet
import androidx.compose.material3.SheetState
import androidx.compose.runtime.Composable
import androidx.compose.ui.Modifier
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.graphics.RectangleShape
import org.rustmath.ui.motion.LocalMotionScale
import org.rustmath.ui.theme.FluidShapes
import org.rustmath.ui.theme.LocalIsDarkTheme

@OptIn(ExperimentalMaterial3Api::class)
@Composable
internal fun FluidModalBottomSheet(
    onDismissRequest: () -> Unit,
    sheetState: SheetState,
    content: @Composable ColumnScope.() -> Unit,
) {
    val dark = LocalIsDarkTheme.current
    val colors = MaterialTheme.colorScheme
    val noBlur = LocalMotionScale.current <= 0f || LocalGlassTier.current == GlassTier.TINTED_TRANSLUCENT
    val opacity = when {
        noBlur -> 0.98f
        dark -> 0.90f
        else -> 0.96f
    }
    ModalBottomSheet(
        onDismissRequest = onDismissRequest,
        sheetState = sheetState,
        shape = FluidShapes.Sheet,
        containerColor = colors.surfaceContainerLow.copy(alpha = opacity),
        contentColor = colors.onSurface,
    ) {
        // M3 positions the sheet inside its outer modifier. Draw inside that offset, below its accessible handle.
        Column(
            modifier = Modifier.fillMaxWidth().opticalGlassChrome(
                shape = RectangleShape,
                tint = Color.Transparent,
                darkTheme = dark,
                physicalHairlinePx = 1f,
            ),
            content = content,
        )
    }
}
