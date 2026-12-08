package org.rustmath.ui.math

import androidx.compose.runtime.Composable
import androidx.compose.runtime.compositionLocalOf
import androidx.compose.ui.text.font.FontFamily
import org.rustmath.editor.model.MathNode
import org.rustmath.editor.model.TokenKind

/**
 * Bundled TeX mathematical font families (Computer Modern / KaTeX metrics).
 *
 * [roman] is used for upright digits, operators, relations, delimiters, and named functions
 * (`sin`, `cos`, `lim`, `ln`, `d`); [mathItalic] is used for mathematical variables and Greek
 * letters (`x`, `y`, `a`, `π`, `θ`, `λ`).
 */
data class MathFontSet(
    val roman: FontFamily,
    val mathItalic: FontFamily,
) {
    companion object {
        val Fallback = MathFontSet(
            roman = FontFamily.Serif,
            mathItalic = FontFamily.Serif,
        )
    }
}

val LocalMathFonts = compositionLocalOf { MathFontSet.Fallback }

@Composable
expect fun rememberMathFontSet(): MathFontSet

/**
 * Shared TeX typography helpers for glyph normalization, italicization, and operator context.
 */
object MathTypography {
    private val GREEK_ITALIC = setOf(
        "π", "α", "β", "γ", "δ", "ε", "ζ", "η", "θ", "ι", "κ", "λ",
        "μ", "ν", "ξ", "ρ", "σ", "τ", "υ", "φ", "χ", "ψ", "ω",
    )

    /** Normalizes display text to authentic TeX Unicode codepoints covered by KaTeX fonts. */
    fun normalizeOperatorGlyph(text: String): String = when (text) {
        "-" -> "−"
        "·", "*" -> "⋅"
        else -> text
    }

    /** Formats a mathematical constant atom for display (`pi -> π`, `inf -> ∞`). */
    fun displayConstantGlyph(text: String): String = when (text) {
        "pi", "\\pi" -> "π"
        "inf", "infty", "\\infty" -> "∞"
        else -> text
    }

    /** True when a display atom should be typeset in TeX math italic (`KaTeX_Math-Italic`). */
    fun isItalicConst(text: String): Boolean {
        val normalized = displayConstantGlyph(text)
        return normalized in GREEK_ITALIC
    }

    /** True when a symbol name should be typeset in TeX math italic (`x`, `y`, `x_1`, `θ`). */
    fun isItalicSymbol(text: String): Boolean {
        if (text.isEmpty()) return false
        if (text in GREEK_ITALIC) return true
        val first = text[0]
        if (!first.isLetter()) return false
        // Single-letter variables and short Greek/ASCII identifiers are italic; multi-word labels stay upright.
        return text.length <= 2 || text.all { it.isLetterOrDigit() || it == '_' } && text.substringBefore('_').length == 1
    }

    /**
     * TeX rule for distinguishing unary prefix `+`/`−` from binary infix operators:
     * a sign at the start of a row or directly after `(`, `,`, an operator, a relation, or a
     * prefix head is unary and receives tight spacing.
     */
    fun isUnaryPrefixContext(prev: MathNode?): Boolean = when (prev) {
        null -> true
        is MathNode.Token -> prev.kind in setOf(
            TokenKind.LPAREN,
            TokenKind.OPERATOR,
            TokenKind.RELATION,
            TokenKind.COMMA,
        )
        is MathNode.FuncHead,
        is MathNode.DerivHead,
        is MathNode.LimitHead,
        is MathNode.SigmaHead -> true
        else -> false
    }
}
