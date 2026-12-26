package org.rustmath.ui.theme

import androidx.compose.material3.Typography
import androidx.compose.ui.text.TextStyle
import androidx.compose.ui.text.font.FontFamily
import androidx.compose.ui.text.font.FontWeight
import androidx.compose.ui.unit.sp

private fun role(size: Int, line: Int, weight: FontWeight = FontWeight.Normal) = TextStyle(
    fontFamily = FontFamily.SansSerif,
    fontWeight = weight,
    fontSize = size.sp,
    lineHeight = line.sp,
)

internal val RustMathTypography = Typography(
    displayLarge = role(56, 64),
    displayMedium = role(44, 52),
    displaySmall = role(36, 44),
    headlineLarge = role(32, 40, FontWeight.SemiBold),
    headlineMedium = role(26, 32, FontWeight.SemiBold),
    headlineSmall = role(22, 28, FontWeight.SemiBold),
    titleLarge = role(20, 26, FontWeight.SemiBold),
    titleMedium = role(16, 22, FontWeight.Medium),
    titleSmall = role(14, 20, FontWeight.Medium),
    bodyLarge = role(15, 22),
    bodyMedium = role(14, 20),
    bodySmall = role(12, 16),
    labelLarge = role(14, 20, FontWeight.Medium),
    labelMedium = role(12, 16, FontWeight.Medium),
    labelSmall = role(11, 16, FontWeight.Medium),
)

/** Use by role, including for corresponding formula fallbacks. */
internal object MathTextSize {
    val Tick = 12.sp
    val Detail = 14.sp
    val Inline = 16.sp
    val Explanation = 18.sp
    val Step = 20.sp
    val Preview = 22.sp
    val Answer = 26.sp
    val Editor = 28.sp
}
