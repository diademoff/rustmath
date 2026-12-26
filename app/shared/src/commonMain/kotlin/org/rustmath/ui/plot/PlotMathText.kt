package org.rustmath.ui.plot

import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.runtime.remember
import androidx.compose.ui.Modifier
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.text.AnnotatedString
import androidx.compose.ui.text.SpanStyle
import androidx.compose.ui.text.TextStyle
import androidx.compose.ui.text.buildAnnotatedString
import androidx.compose.ui.text.font.FontStyle
import androidx.compose.ui.text.font.FontWeight
import androidx.compose.ui.text.style.TextDirection
import org.rustmath.ui.math.MathFontSet
import org.rustmath.ui.math.MathTypography
import org.rustmath.ui.math.rememberMathFontSet

// The bridge emits an exact expression for a sample, but only rounded micro-unit coordinates.
// Format the label itself. Deriving it from the coordinates would lose exact angles.
private val angle = Regex("""([+−-]?)(?:\(([−-]?)(\d+)/(\d+)\)|(\d+)(?:/(\d+))?)[*·⋅]pi""")
private val simpleAngle = Regex("""([+−-]?)(?:(\d+)[*·⋅])?pi(?:/(\d+))?""")
private val termBreak = Regex(""" (?:[+−=-]|→|≈) """)
private val mathWords = Regex("""[A-Za-z]+""")
private val functions = setOf("pi", "inf", "sin", "cos", "tan", "cot", "ln", "log", "lim", "exp", "sqrt", "abs", "Re", "Im")
private val integerPower = Regex("""\^([−-]?\d+)(?=$|[ )+*/=,])""")
private const val SUPERSCRIPTS = "⁰¹²³⁴⁵⁶⁷⁸⁹"
private val variable = Regex("""[a-zA-Z]+|[α-ω]""")

private fun angleText(sign: String, numerator: String, denominator: String): String? {
    if (denominator.isNotEmpty() && denominator.all { it == '0' }) return null
    val coefficient = if (numerator == "1") "" else numerator
    val divisor = if (denominator == "1" || denominator.isEmpty()) "" else "/$denominator"
    return sign.replace('-', '−') + coefficient + "π" + divisor
}

private fun formatTerm(term: String): String {
    angle.matchEntire(term)?.let { match ->
        val (sign, innerSign, n, d, flatN, flatD) = match.destructured
        if (sign.isNotEmpty() && innerSign.isNotEmpty()) return term
        return angleText(sign + innerSign, n + flatN, d + flatD) ?: term
    }
    simpleAngle.matchEntire(term)?.let { match ->
        val (sign, n, d) = match.destructured
        return angleText(sign, n, d) ?: term
    }
    if (term.any { it.isLetter() && it !in 'a'..'z' && it !in 'A'..'Z' && it !in 'α'..'ω' }) return term
    if (mathWords.findAll(term).any { it.value.length > 1 && it.value !in functions }) return term
    val symbols = mathWords.replace(term) { MathTypography.displayConstantGlyph(it.value) }
    val powers = if (symbols.count { it == '^' } > 1) symbols else integerPower.replace(symbols) { match ->
        buildString {
            for (ch in match.groupValues[1]) append(if (ch in '0'..'9') SUPERSCRIPTS[ch - '0'] else '⁻')
        }
    }
    return powers.replace('-', '−').replace('*', '⋅')
}

/** Recognize whole terms only. Keep grouping and precedence intact for unfamiliar expressions. */
internal fun plotMathText(raw: String): String = buildString {
    var start = 0
    for (separator in termBreak.findAll(raw)) {
        append(formatTerm(raw.substring(start, separator.range.first)))
        append(separator.value.replace('-', '−'))
        start = separator.range.last + 1
    }
    append(formatTerm(raw.substring(start)))
}

internal fun plotMathString(text: String, fonts: MathFontSet): AnnotatedString = buildAnnotatedString {
    append(text)
    // Let system fonts handle localized prose surrounding a mathematical fragment.
    val start = text.indexOf('\u2066').let { if (it < 0) 0 else it + 1 }
    val end = text.lastIndexOf('\u2069').let { if (it < start) text.length else it }
    val math = text.substring(start, end)
    if (math.isBlank() || math.any { it.isLetter() && it.code >= 0x400 && it != 'ℤ' && it != 'ℝ' }) {
        return@buildAnnotatedString
    }
    if (mathWords.findAll(math).any { it.value.length > 1 && it.value !in functions }) return@buildAnnotatedString
    addStyle(SpanStyle(fontFamily = fonts.roman), start, end)
    for (match in variable.findAll(math)) {
        if (match.value.length == 1 && MathTypography.isItalicSymbol(match.value)) {
            addStyle(
                SpanStyle(fontFamily = fonts.mathItalic, fontStyle = FontStyle.Italic),
                start + match.range.first,
                start + match.range.last + 1,
            )
        }
    }
}

@Composable
internal fun PlotMathText(
    text: String,
    modifier: Modifier = Modifier,
    style: TextStyle = MaterialTheme.typography.labelLarge,
    color: Color = Color.Unspecified,
    fontWeight: FontWeight? = null,
) {
    val fonts = rememberMathFontSet()
    val label = remember(text, fonts) { plotMathString(plotMathText(text), fonts) }
    Text(
        text = label,
        modifier = modifier,
        style = style.copy(textDirection = TextDirection.ContentOrLtr),
        color = color,
        fontWeight = fontWeight,
    )
}
