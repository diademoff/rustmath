package org.rustmath.ui.math

import androidx.compose.runtime.Composable
import androidx.compose.runtime.remember
import androidx.compose.ui.text.font.FontFamily
import androidx.compose.ui.text.font.FontStyle
import androidx.compose.ui.text.font.FontWeight
import androidx.compose.ui.text.platform.Font

private val DesktopMathFonts: MathFontSet by lazy {
    MathFontSet(
        roman = FontFamily(
            Font("fonts/KaTeX_Main-Regular.ttf", FontWeight.Normal, FontStyle.Normal),
            Font("fonts/KaTeX_Main-Bold.ttf", FontWeight.Bold, FontStyle.Normal),
            Font("fonts/KaTeX_Main-Italic.ttf", FontWeight.Normal, FontStyle.Italic),
        ),
        mathItalic = FontFamily(
            Font("fonts/KaTeX_Math-Italic.ttf", FontWeight.Normal, FontStyle.Italic),
        ),
    )
}

@Composable
actual fun rememberMathFontSet(): MathFontSet = remember { DesktopMathFonts }
