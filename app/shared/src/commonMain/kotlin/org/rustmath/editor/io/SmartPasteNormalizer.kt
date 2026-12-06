package org.rustmath.editor.io

import org.rustmath.editor.model.MathNode
import org.rustmath.editor.model.RowNode
import org.rustmath.editor.model.TokenKind

/**
 * Smart paste preprocessor for non-protocol clipboard text:
 * - Normalizes Unicode superscript runs (`x²`, `x⁻¹`, `2ⁿ`) into `^(...)`.
 * - Normalizes Unicode subscript runs (`a₁`, `log₂(8)`, `log₁₀(x)`) into `_...` / `log10`.
 * - Splits mixed alphanumeric identifiers (`x2y` -> `[x, 2, y]`) while preserving known calls.
 */
internal object SmartPasteNormalizer {
    private val SUPERSCRIPT_MAP = mapOf(
        '⁰' to '0', '¹' to '1', '²' to '2', '³' to '3', '⁴' to '4',
        '⁵' to '5', '⁶' to '6', '⁷' to '7', '⁸' to '8', '⁹' to '9',
        '⁺' to '+', '⁻' to '-', 'ⁿ' to 'n', 'ⁱ' to 'i',
    )

    private val SUBSCRIPT_MAP = mapOf(
        '₀' to '0', '₁' to '1', '₂' to '2', '₃' to '3', '₄' to '4',
        '₅' to '5', '₆' to '6', '₇' to '7', '₈' to '8', '₉' to '9',
    )

    fun normalizePlaintext(input: String): String {
        val sb = StringBuilder(input.length + 8)
        var i = 0
        while (i < input.length) {
            val ch = input[i]
            if (ch in SUPERSCRIPT_MAP) {
                val run = StringBuilder()
                while (i < input.length && input[i] in SUPERSCRIPT_MAP) {
                    run.append(SUPERSCRIPT_MAP.getValue(input[i]))
                    i++
                }
                sb.append("^(").append(run).append(')')
                continue
            }
            if (ch in SUBSCRIPT_MAP) {
                val run = StringBuilder()
                while (i < input.length && input[i] in SUBSCRIPT_MAP) {
                    run.append(SUBSCRIPT_MAP.getValue(input[i]))
                    i++
                }
                // `log₂(x)` -> `log2(x)`, `log₁₀(x)` -> `log10(x)`, general `a₁` -> `a_1`.
                val trailingLog = sb.length >= 3 && sb.substring(sb.length - 3) == "log" &&
                    (sb.length == 3 || !sb[sb.length - 4].isLetter())
                if (trailingLog && (run.toString() == "2" || run.toString() == "10")) {
                    sb.append(run)
                } else {
                    sb.append('_').append(run)
                }
                continue
            }
            sb.append(ch)
            i++
        }
        return sb.toString()
    }

    /**
     * Splits mixed alphanumeric identifiers (e.g. `x2y` -> `[x, 2, y]`, `x2` -> `[x, 2]`, `xy` -> `[x, y]`)
     * while preserving `a_1` subscripts cleanly.
     */
    fun splitAlnumIdentifier(
        ident: String,
        parseSubRow: (String) -> RowNode,
    ): List<MathNode> {
        val underscoreIdx = ident.indexOf('_')
        if (underscoreIdx > 0) {
            val base = ident.substring(0, underscoreIdx)
            val subRaw = ident.substring(underscoreIdx + 1)
            val subRow = if (subRaw.isEmpty()) RowNode() else parseSubRow(subRaw)
            return listOf(MathNode.Token(TokenKind.VARIABLE, base), MathNode.Sub(subRow))
        }

        // Mixed letters and digits (`x2`, `x2y`, `ab3c`): split into alternating letter/digit tokens.
        if (ident.any { it.isDigit() } && ident.any { it.isLetter() }) {
            val out = mutableListOf<MathNode>()
            var i = 0
            while (i < ident.length) {
                if (ident[i].isDigit()) {
                    out.add(MathNode.Token(TokenKind.DIGIT, ident[i].toString()))
                    i++
                } else {
                    val start = i
                    while (i < ident.length && ident[i].isLetter()) i++
                    val letters = ident.substring(start, i)
                    if (letters.length in 2..3 && letters !in SHORT_FUNC_WORDS) {
                        letters.forEach { out.add(MathNode.Token(TokenKind.VARIABLE, it.toString())) }
                    } else {
                        out.add(MathNode.Token(TokenKind.VARIABLE, letters))
                    }
                }
            }
            return out
        }

        if (ident.length in 2..3 && ident.all { it.isLetter() } && ident !in SHORT_FUNC_WORDS) {
            return ident.map { MathNode.Token(TokenKind.VARIABLE, it.toString()) }
        }
        return listOf(MathNode.Token(TokenKind.VARIABLE, ident))
    }

    private val SHORT_FUNC_WORDS = setOf("sin", "cos", "tan", "cot", "sec", "csc", "log", "det")
}
