package org.rustmath.ui

import androidx.compose.runtime.Composable

/** Intercepts platform system-back navigation when [enabled] is true. */
@Composable
expect fun PlatformBackHandler(
    enabled: Boolean,
    onBack: () -> Unit,
)
