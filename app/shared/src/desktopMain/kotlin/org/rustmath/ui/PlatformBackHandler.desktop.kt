package org.rustmath.ui

import androidx.compose.runtime.Composable

@Composable
actual fun PlatformBackHandler(
    enabled: Boolean,
    onBack: () -> Unit,
) {
    // Desktop relies on explicit toolbar back actions and Escape shortcuts.
}
