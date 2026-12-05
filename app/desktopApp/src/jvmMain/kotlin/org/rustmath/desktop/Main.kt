package org.rustmath.desktop

import androidx.compose.ui.unit.dp
import androidx.compose.ui.window.Window
import androidx.compose.ui.window.application
import androidx.compose.ui.window.rememberWindowState
import org.rustmath.ui.RustMathApp

fun main() = application {
    Window(
        onCloseRequest = ::exitApplication,
        title = "RustMath",
        state = rememberWindowState(width = 430.dp, height = 880.dp),
    ) {
        RustMathApp()
    }
}
