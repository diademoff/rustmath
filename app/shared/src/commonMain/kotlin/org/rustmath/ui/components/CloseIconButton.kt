package org.rustmath.ui.components

import androidx.compose.foundation.layout.size
import androidx.compose.material3.Icon
import androidx.compose.material3.IconButton
import androidx.compose.material3.MaterialTheme
import androidx.compose.runtime.Composable
import androidx.compose.ui.Modifier
import org.rustmath.ui.icons.RustMathIcons
import org.rustmath.ui.motion.pressBounce
import org.rustmath.ui.theme.FluidSize

@Composable
internal fun CloseIconButton(label: String, onClose: () -> Unit) {
    IconButton(onClick = onClose, modifier = Modifier.size(FluidSize.TouchTarget).pressBounce()) {
        Icon(
            imageVector = RustMathIcons.Close,
            contentDescription = label,
            tint = MaterialTheme.colorScheme.onSurfaceVariant,
            modifier = Modifier.size(FluidSize.IconMedium),
        )
    }
}
