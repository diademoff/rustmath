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
        '⁺' to '+', '⁻' to '-', 'ⁿ' to 'n', 'ⁱ' to 'i', 'ˣ' to 'x',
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
            if (ch == '\\' && i + 1 < input.length && input[i + 1] in THIN_SPACE_CMDS) {
                sb.append(' ')
                i += 2
                continue
            }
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
        return normalizeIntegrals(sb.toString())
    }

    /** Rewrites pasted indefinite LaTeX/Unicode integrals (`\int dy/y`, `∫ (x^2+e^x) dx`) to `integral(body, var)`. */
    private fun normalizeIntegrals(text: String): String {
        if (!text.contains("\\int") && !text.contains('∫')) return text
        val sb = StringBuilder(text.length + 16)
        var i = 0
        while (i < text.length) {
            val tokenLen = integralTokenLength(text, i)
            if (tokenLen == 0) {
                sb.append(text[i])
                i++
                continue
            }
            var bodyStart = i + tokenLen
            while (bodyStart < text.length && text[bodyStart].isWhitespace()) bodyStart++
            if (bodyStart >= text.length || text[bodyStart] == '_' || text[bodyStart] == '^') {
                sb.append(text, i, i + tokenLen)
                i += tokenLen
                continue
            }
            val spanEnd = findIntegralSpanEnd(text, bodyStart)
            val parsed = splitIntegralSpan(text.substring(bodyStart, spanEnd).trim())
            if (parsed != null) {
                sb.append("integral(").append(parsed.first).append(", ").append(parsed.second).append(')')
                i = spanEnd
            } else {
                sb.append(text, i, i + tokenLen)
                i += tokenLen
            }
        }
        return sb.toString()
    }

    private fun integralTokenLength(text: String, idx: Int): Int = when {
        text[idx] == '∫' -> 1
        text.startsWith("\\int", idx) && (idx + 4 >= text.length || !text[idx + 4].isLetter()) -> 4
        else -> 0
    }

    private fun findIntegralSpanEnd(text: String, start: Int): Int {
        var j = start
        var parens = 0
        var braces = 0
        var stoppedByIntegral = false
        while (j < text.length) {
            val c = text[j]
            when {
                c == '(' -> parens++
                c == ')' -> if (parens > 0) parens-- else break
                c == '{' -> braces++
                c == '}' -> if (braces > 0) braces-- else break
                parens == 0 && braces == 0 && c in INTEGRAL_DELIMS -> break
                parens == 0 && braces == 0 && integralTokenLength(text, j) > 0 -> {
                    stoppedByIntegral = true
                    break
                }
            }
            j++
        }
        if (stoppedByIntegral) {
            // Keep a binary `+`/`-` between sibling integrals outside the first integrand.
            var k = j
            while (k > start && text[k - 1].isWhitespace()) k--
            if (k > start && text[k - 1] in "+-−") return k - 1
        }
        return j
    }

    private fun splitIntegralSpan(span: String): Pair<String, String>? {
        if (span.isEmpty()) return null
        extractFracParts(span)?.let { (num, den) ->
            splitTrailingDifferential(num)?.let { (bodyNum, variable) ->
                return "\\frac{$bodyNum}{$den}" to variable
            }
        }
        // Leading differential fraction `dy/y` or `dy/(y+1)`.
        if (span.length >= 4 && span[0] == 'd' && span[1].isAsciiLetter()) {
            var slash = 2
            while (slash < span.length && span[slash].isWhitespace()) slash++
            if (slash < span.length && span[slash] == '/') {
                val den = span.substring(slash + 1).trim()
                if (den.isNotEmpty()) return "1/$den" to span[1].toString()
            }
        }
        return splitTrailingDifferential(span)
    }

    private fun splitTrailingDifferential(text: String): Pair<String, String>? {
        val trimmed = text.trim()
        if (trimmed.length < 2) return null
        val variable = trimmed.last()
        if (!variable.isAsciiLetter() || trimmed[trimmed.length - 2] != 'd') return null
        val dIdx = trimmed.length - 2
        if (dIdx == 0) return "1" to variable.toString()
        val prev = trimmed[dIdx - 1]
        if (prev.isLetterOrDigit() || prev == '_') return null
        val rawBody = stripTrailingMul(trimmed.substring(0, dIdx).trim())
        if (rawBody.isEmpty()) return "1" to variable.toString()
        return unwrapBalancedParens(rawBody) to variable.toString()
    }

    private fun stripTrailingMul(text: String): String = when {
        text.endsWith("\\cdot") -> text.removeSuffix("\\cdot").trimEnd()
        text.endsWith("\\times") -> text.removeSuffix("\\times").trimEnd()
        text.isNotEmpty() && text.last() in "*·×" -> text.dropLast(1).trimEnd()
        else -> text
    }

    private fun extractFracParts(span: String): Pair<String, String>? {
        if (!span.startsWith("\\frac")) return null
        var idx = 5
        while (idx < span.length && span[idx].isWhitespace()) idx++
        val (num, afterNum) = readBraceGroup(span, idx) ?: return null
        var denStart = afterNum
        while (denStart < span.length && span[denStart].isWhitespace()) denStart++
        val (den, afterDen) = readBraceGroup(span, denStart) ?: return null
        return if (afterDen == span.length) num to den else null
    }

    private fun readBraceGroup(text: String, openIdx: Int): Pair<String, Int>? {
        if (openIdx >= text.length || text[openIdx] != '{') return null
        var depth = 0
        for (i in openIdx until text.length) {
            when (text[i]) {
                '{' -> depth++
                '}' -> {
                    depth--
                    if (depth == 0) return text.substring(openIdx + 1, i) to (i + 1)
                }
            }
        }
        return null
    }

    private fun unwrapBalancedParens(text: String): String {
        if (text.length < 2 || text.first() != '(' || text.last() != ')') return text
        var depth = 0
        for (i in text.indices) {
            when (text[i]) {
                '(' -> depth++
                ')' -> {
                    depth--
                    if (depth == 0) return if (i == text.lastIndex) text.substring(1, text.lastIndex).trim() else text
                }
            }
        }
        return text
    }

    private fun Char.isAsciiLetter(): Boolean = this in 'a'..'z' || this in 'A'..'Z'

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

    private val THIN_SPACE_CMDS = setOf(',', ';', ':')
    private val INTEGRAL_DELIMS = setOf('=', '<', '>', '≤', '≥', '≠', ',', ';')
    private val SHORT_FUNC_WORDS = setOf("sin", "cos", "tan", "cot", "sec", "csc", "log", "det")
}
