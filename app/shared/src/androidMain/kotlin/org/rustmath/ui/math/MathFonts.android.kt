package org.rustmath.ui.math

import androidx.compose.runtime.Composable
import androidx.compose.runtime.remember
import androidx.compose.ui.platform.LocalContext
import androidx.compose.ui.text.font.Font
import androidx.compose.ui.text.font.FontFamily
import androidx.compose.ui.text.font.FontStyle
import androidx.compose.ui.text.font.FontWeight

@Composable
actual fun rememberMathFontSet(): MathFontSet {
    val assets = LocalContext.current.assets
    return remember(assets) {
        MathFontSet(
            roman = FontFamily(
                Font("fonts/KaTeX_Main-Regular.ttf", assets, FontWeight.Normal, FontStyle.Normal),
                Font("fonts/KaTeX_Main-Bold.ttf", assets, FontWeight.Bold, FontStyle.Normal),
                Font("fonts/KaTeX_Main-Italic.ttf", assets, FontWeight.Normal, FontStyle.Italic),
            ),
            mathItalic = FontFamily(
                Font("fonts/KaTeX_Math-Italic.ttf", assets, FontWeight.Normal, FontStyle.Italic),
            ),
        )
    }
}
