package org.rustmath.android

import android.os.Bundle
import androidx.activity.ComponentActivity
import androidx.activity.compose.setContent
import androidx.activity.enableEdgeToEdge
import org.rustmath.state.LocalStorage
import org.rustmath.ui.RustMathApp

class MainActivity : ComponentActivity() {
    override fun onCreate(savedInstanceState: Bundle?) {
        super.onCreate(savedInstanceState)
        enableEdgeToEdge()
        LocalStorage.init(applicationContext.filesDir)
        setContent {
            RustMathApp()
        }
    }
}
