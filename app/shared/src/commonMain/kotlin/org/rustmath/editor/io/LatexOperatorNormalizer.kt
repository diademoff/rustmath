package org.rustmath.editor.io

/**
 * Rewrites LaTeX calculus, summation, binomial, and explicit-base logarithm operators
 * into canonical structured calls accepted by [TextToAstParser].
 */
internal object LatexOperatorNormalizer {
    fun normalize(input: String): String {
        var s = normalizeDerivatives(input)
        s = normalizeLimits(s)
        s = normalizeSums(s)
        s = normalizeDefiniteIntegrals(s)
        s = normalizeBinomAndLogBase(s)
        return s
    }

    // Prime notation would lose the independent variable of each equation.
    fun odeDerivatives(input: String, explicitVariable: Boolean): String {
        val second = ODE_DERIV2_REGEX.replace(input) { m ->
            val (dep, variable) = m.destructured
            val derivative = if (explicitVariable) "nderivation_diff($variable, 2, $dep)" else "$dep''"
            boundarySpace(input, m.range.first) + derivative
        }
        return ODE_DERIV1_REGEX.replace(second) { m ->
            val (dep, variable) = m.destructured
            val derivative = if (explicitVariable) "derivation_diff($variable, $dep)" else "$dep'"
            boundarySpace(second, m.range.first) + derivative
        }
    }

    private fun normalizeDerivatives(input: String): String {
        if (!input.contains("\\frac")) return input
        val implicit = IMPLICIT_DERIV_PREFIX_REGEX.matchEntire(input.trim())
        if (implicit != null) {
            val dep = implicit.groupValues[1].trim()
            val indep = implicit.groupValues[2].trim()
            val eqBody = implicit.groupValues[3].trim()
            val isImplicitEq = dep != indep &&
                eqBody.contains('=') &&
                !eqBody.contains("\\frac") &&
                !eqBody.contains("$dep(") &&
                eqBody.contains(indep) &&
                eqBody.contains(dep)
            if (isImplicitEq) {
                return "derivation_diff($indep, {$eqBody})"
            }
        }
        var s = odeDerivatives(input, explicitVariable = false)
        val implicitEq = IMPLICIT_DIFF_EQ_ZERO_REGEX.matchEntire(s.trim())
        if (implicitEq != null) {
            val indep = implicitEq.groupValues[1].trim()
            val body = implicitEq.groupValues[2].trim()
            if (indep == "x" && body.contains('y') && !body.contains('=') && !body.contains("\\frac")) {
                return "derivation_diff(x, {$body = 0})"
            }
        }
        s = rewritePrefixOperator(s, OP_DERIV_N_REGEX) { m, body ->
            "nderivation_diff(${m.groupValues[2].trim()}, ${m.groupValues[1].trim()}, $body)"
        }
        s = rewritePrefixOperator(s, OP_DERIV_1_REGEX) { m, body ->
            "derivation_diff(${m.groupValues[1].trim()}, $body)"
        }
        return s
    }

    private fun normalizeLimits(input: String): String {
        if (!input.contains("\\lim")) return input
        val sb = StringBuilder(input.length + 16)
        var i = 0
        while (i < input.length) {
            if (!input.startsWith("\\lim", i) || (i + 4 < input.length && input[i + 4].isLetter())) {
                sb.append(input[i++])
                continue
            }
            val j = skipWs(input, i + 4)
            if (j >= input.length || input[j] != '_') {
                sb.append("\\lim")
                i += 4
                continue
            }
            val (sub, afterSub) = readArg(input, skipWs(input, j + 1)) ?: run {
                sb.append("\\lim")
                i += 4
                continue
            }
            val arrow = LIM_ARROW_REGEX.find(sub)
            if (arrow == null) {
                sb.append(input, i, afterSub)
                i = afterSub
                continue
            }
            val variable = sub.substring(0, arrow.range.first).trim()
            val (fnName, target) = parseLimitDirection(sub.substring(arrow.range.last + 1).trim())
            val bodyStart = skipWs(input, afterSub)
            val bodyEnd = scanOperatorBodyEnd(input, bodyStart)
            val body = unwrapSingleParens(input.substring(bodyStart, bodyEnd).trim())
            appendSpaced(sb, "$fnName($variable, $target, $body)")
            i = bodyEnd
        }
        return sb.toString()
    }

    private fun parseLimitDirection(raw: String): Pair<String, String> {
        val target = if (raw.startsWith('{') && readArg(raw, 0)?.second == raw.length && raw.endsWith('}')) {
            raw.substring(1, raw.lastIndex).trim()
        } else raw
        val suffix = LIMIT_SIDE.find(target) ?: return "lim" to target
        val point = target.substring(0, suffix.range.first).trim()
        if (point.isEmpty()) return "lim" to target
        val direction = if ('+' in suffix.value || '⁺' in suffix.value) "lim_right" else "lim_left"
        return direction to point
    }

    private fun normalizeSums(input: String): String {
        if (!input.contains("\\sum")) return input
        val sb = StringBuilder(input.length + 16)
        var i = 0
        while (i < input.length) {
            if (!input.startsWith("\\sum", i) || (i + 4 < input.length && input[i + 4].isLetter())) {
                sb.append(input[i++])
                continue
            }
            val (sub, sup, afterBounds) = readSubSupPair(input, i + 4)
            if (sub == null || sup == null || !sub.contains('=')) {
                sb.append(input, i, afterBounds)
                i = afterBounds
                continue
            }
            val eqIdx = sub.indexOf('=')
            val variable = sub.substring(0, eqIdx).trim()
            val lower = sub.substring(eqIdx + 1).trim()
            val bodyStart = skipWs(input, afterBounds)
            val bodyEnd = scanOperatorBodyEnd(input, bodyStart)
            val body = unwrapSingleParens(input.substring(bodyStart, bodyEnd).trim())
            appendSpaced(sb, "sigma_def($variable, $lower, $sup, $body)")
            i = bodyEnd
        }
        return sb.toString()
    }

    private fun normalizeDefiniteIntegrals(input: String): String {
        if (!input.contains("\\int")) return input
        val sb = StringBuilder(input.length + 16)
        var i = 0
        while (i < input.length) {
            if (!input.startsWith("\\int", i) || (i + 4 < input.length && input[i + 4].isLetter())) {
                sb.append(input[i++])
                continue
            }
            val (sub, sup, afterBounds) = readSubSupPair(input, i + 4)
            if (sub == null || sup == null) {
                sb.append("\\int")
                i += 4
                continue
            }
            val bodyStart = skipWs(input, afterBounds)
            val bodyEnd = SmartPasteNormalizer.findIntegralSpanEnd(input, bodyStart)
            val span = input.substring(bodyStart, bodyEnd).trim()
            val parsed = SmartPasteNormalizer.splitIntegralSpanExternal(span)
            if (parsed != null) {
                appendSpaced(sb, "integral_def($sub, $sup, ${parsed.first}, ${parsed.second})")
                i = bodyEnd
            } else {
                sb.append(input, i, afterBounds)
                i = afterBounds
            }
        }
        return sb.toString()
    }

    private fun normalizeBinomAndLogBase(input: String, depth: Int = 0): String {
        if (depth > 64) throw PasteLimitExceeded()
        var s = input
        while (true) {
            val idx = s.indexOf("\\binom")
            if (idx < 0) break
            val (n, afterN) = readArg(s, skipWs(s, idx + 6)) ?: break
            val (k, afterK) = readArg(s, skipWs(s, afterN)) ?: break
            s = s.substring(0, idx) + boundarySpace(s, idx) + "choose($n, $k)" + s.substring(afterK)
        }
        val sb = StringBuilder(s.length + 8)
        var i = 0
        while (i < s.length) {
            val isBackslashLog = s.startsWith("\\log", i) && (i + 4 >= s.length || !s[i + 4].isLetter())
            val isPlainLog = !isBackslashLog && s.startsWith("log", i) &&
                (i == 0 || !s[i - 1].isLetter()) && (i + 3 < s.length && s[i + 3] == '_')
            if (!isBackslashLog && !isPlainLog) {
                sb.append(s[i++])
                continue
            }
            val afterName = i + if (isBackslashLog) 4 else 3
            var scripts = readSubSupPair(s, afterName, multiDigitSub = true)
            val base0 = scripts.first
            if (base0 != null) {
                var argPair = readLogArgument(s, skipWs(s, scripts.third), 0)
                if (argPair.first.isEmpty() && base0.length > 1 && base0.all(Char::isDigit)) {
                    val single = readSubSupPair(s, afterName, multiDigitSub = false)
                    if (single.first != null) {
                        val fallbackArg = readLogArgument(s, skipWs(s, single.third), 0)
                        if (fallbackArg.first.isNotEmpty()) {
                            scripts = single
                            argPair = fallbackArg
                        }
                    }
                }
                val (base, exp, _) = scripts
                val (arg, afterArg) = argPair
                if (base != null && arg.isNotEmpty()) {
                    val innerArg = if (arg.contains("log")) normalizeBinomAndLogBase(arg, depth + 1) else arg
                    val innerBase = if (base.contains("log")) normalizeBinomAndLogBase(base, depth + 1) else base
                    val call = "log($innerArg, $innerBase)"
                    appendSpaced(sb, if (exp != null) "($call)^($exp)" else call)
                    i = afterArg
                    continue
                }
            }
            sb.append(s, i, afterName)
            i = afterName
        }
        return sb.toString()
    }

    private fun rewritePrefixOperator(
        input: String,
        regex: Regex,
        build: (MatchResult, String) -> String,
    ): String {
        var s = input
        while (true) {
            val m = regex.find(s) ?: break
            val (body, bodyEnd) = readCallOrAtom(s, skipWs(s, m.range.last + 1))
            if (body.isEmpty()) break
            s = s.substring(0, m.range.first) + boundarySpace(s, m.range.first) + build(m, body) + s.substring(bodyEnd)
        }
        return s
    }

    private fun readSubSupPair(
        text: String,
        start: Int,
        multiDigitSub: Boolean = false,
    ): Triple<String?, String?, Int> {
        var sub: String? = null
        var sup: String? = null
        var idx = skipWs(text, start)
        repeat(2) {
            if (idx < text.length && text[idx] == '_' && sub == null) {
                val parsed = readArg(text, skipWs(text, idx + 1), multiDigit = multiDigitSub) ?: return@repeat
                sub = parsed.first
                idx = skipWs(text, parsed.second)
            } else if (idx < text.length && text[idx] == '^' && sup == null) {
                val parsed = readArg(text, skipWs(text, idx + 1)) ?: return@repeat
                sup = parsed.first
                idx = skipWs(text, parsed.second)
            }
        }
        return Triple(sub, sup, idx)
    }

    private fun readArg(text: String, start: Int, multiDigit: Boolean = false): Pair<String, Int>? {
        if (start >= text.length) return null
        if (text[start] == '{') return readBalanced(text, start, '{', '}')
        if (text[start] == '\\') {
            var j = start + 1
            while (j < text.length && text[j].isLetter()) j++
            return text.substring(start, j) to j
        }
        if (multiDigit && text[start].isDigit()) {
            var j = start + 1
            while (j < text.length && text[j].isDigit()) j++
            return text.substring(start, j) to j
        }
        return text[start].toString() to (start + 1)
    }

    private fun readCallOrAtom(text: String, start: Int): Pair<String, Int> {
        if (start >= text.length) return "" to start
        return when (text[start]) {
            '(' -> readGroupedWithOptionalPower(text, start, '(', ')')
            '[' -> readGroupedWithOptionalPower(text, start, '[', ']')
            '{' -> readBalanced(text, start, '{', '}')
            else -> {
                val end = scanOperatorBodyEnd(text, start)
                text.substring(start, end).trim() to end
            }
        }
    }

    private fun readGroupedWithOptionalPower(
        text: String,
        start: Int,
        open: Char,
        close: Char,
    ): Pair<String, Int> {
        val (inner, afterGroup) = readBalanced(text, start, open, close)
        val ws = skipWs(text, afterGroup)
        if (ws < text.length && text[ws] == '^') {
            val expParsed = readArg(text, skipWs(text, ws + 1))
            if (expParsed != null) {
                return "($inner)^(${expParsed.first})" to expParsed.second
            }
        }
        return inner to afterGroup
    }

    /** Reads a single `\log` argument (`x`, `2.5`, `x_\alpha`, `abs(x-1)`, `\sqrt[3]{x}`, `\sin x`, `\log_3 x`). */
    private fun readLogArgument(text: String, start: Int, depth: Int): Pair<String, Int> {
        if (start >= text.length || depth > 8) return "" to start
        val ch = text[start]
        if (ch == '(' || ch == '[' || ch == '{') {
            return readBalanced(text, start, ch, if (ch == '(') ')' else if (ch == '[') ']' else '}')
        }
        var end = start
        if (ch == '\\') {
            end++
            while (end < text.length && text[end].isLetter()) end++
            if (end == start + 1) return "" to start
            val cmd = text.substring(start + 1, end)
            end = consumeSubSup(text, consumeOptionalBracketAndBraces(text, end))
            val ws = skipWs(text, end)
            if (ws < text.length && text[ws] == '(') {
                end = consumeSubSup(text, readBalanced(text, ws, '(', ')').second)
            } else if (cmd in UNARY_LATEX_FUNCS) {
                val (arg, argEnd) = readLogArgument(text, ws, depth + 1)
                if (arg.isNotEmpty()) end = argEnd
            }
        } else if (ch.isLetterOrDigit()) {
            end++
            while (end < text.length && (text[end].isLetterOrDigit() ||
                    (text[end] == '.' && end + 1 < text.length && text[end + 1].isDigit()))
            ) end++
            end = consumeSubSup(text, end)
            if (end < text.length && text[end] == '(') {
                end = consumeSubSup(text, readBalanced(text, end, '(', ')').second)
            }
        } else {
            return "" to start
        }
        return text.substring(start, end) to end
    }

    private fun consumeOptionalBracketAndBraces(text: String, from: Int): Int {
        var end = from
        var group = skipWs(text, end)
        if (group < text.length && text[group] == '[') {
            end = readBalanced(text, group, '[', ']').second
            group = skipWs(text, end)
        }
        while (group < text.length && text[group] == '{') {
            end = readBalanced(text, group, '{', '}').second
            group = skipWs(text, end)
        }
        return end
    }

    private fun consumeSubSup(text: String, from: Int): Int {
        var end = from
        repeat(2) {
            val ws = skipWs(text, end)
            if (ws < text.length && (text[ws] == '^' || text[ws] == '_')) {
                end = readArg(text, skipWs(text, ws + 1), multiDigit = text[ws] == '_')?.second ?: return end
            } else return end
        }
        return end
    }

    private fun readBalanced(text: String, openIdx: Int, open: Char, close: Char): Pair<String, Int> {
        var depth = 0
        for (i in openIdx until text.length) {
            when (text[i]) {
                open -> depth++
                close -> {
                    depth--
                    if (depth == 0) return text.substring(openIdx + 1, i).trim() to (i + 1)
                }
            }
        }
        return text.substring(openIdx + 1).trim() to text.length
    }

    private fun scanOperatorBodyEnd(text: String, start: Int): Int {
        var j = start
        var parens = 0
        var braces = 0
        while (j < text.length) {
            when (text[j]) {
                '(' -> parens++
                ')' -> if (parens > 0) parens-- else break
                '{' -> braces++
                '}' -> if (braces > 0) braces-- else break
                '=', '<', '>', '≤', '≥', '≠', ',', ';' -> if (parens == 0 && braces == 0) break
            }
            j++
        }
        return j
    }

    private fun unwrapSingleParens(text: String): String {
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

    private fun skipWs(text: String, start: Int): Int {
        var i = start
        while (i < text.length && text[i].isWhitespace()) i++
        return i
    }

    /** Keeps a rewritten operator from gluing onto a preceding identifier (`\cdotlog`). */
    private fun boundarySpace(text: String, idx: Int): String =
        if (idx > 0 && text[idx - 1].isLetterOrDigit()) " " else ""

    private fun appendSpaced(sb: StringBuilder, text: String) {
        if (sb.isNotEmpty() && sb.last().isLetterOrDigit()) sb.append(' ')
        sb.append(text)
    }

    private val UNARY_LATEX_FUNCS = setOf(
        "sin", "cos", "tan", "cot", "sec", "csc", "tg", "ctg",
        "arcsin", "arccos", "arctan", "arccot", "arctg", "arcctg",
        "sinh", "cosh", "tanh", "coth", "ln", "log", "lg", "exp",
    )
    private val LIMIT_SIDE = Regex("""(?:\^\s*(?:\{\s*[+−-]\s*\}|[+−-])|[+−-]\s*0|[⁺⁻])$""")
    private val LIM_ARROW_REGEX = Regex("""\\rightarrow|\\to|→|->""")
    private val IMPLICIT_DERIV_PREFIX_REGEX = Regex(
        """\\frac\{\s*d\s*([a-zA-Z])\s*\}\{\s*d\s*([a-zA-Z])\s*\}\s*[,;]+\s*(.+)""",
        RegexOption.DOT_MATCHES_ALL,
    )
    private val IMPLICIT_DIFF_EQ_ZERO_REGEX = Regex(
        """\\frac\{\s*d\s*\}\{\s*d\s*([a-zA-Z])\s*\}\s*\((.+)\)\s*=\s*0""",
        RegexOption.DOT_MATCHES_ALL,
    )
    private val ODE_DERIV2_REGEX = Regex("""\\frac\{\s*d\s*\^\s*\{?\s*2\s*\}?\s*([a-zA-Z])\s*\}\{\s*d\s*([a-zA-Z])\s*\^\s*\{?\s*2\s*\}?\s*\}""")
    private val ODE_DERIV1_REGEX = Regex("""\\frac\s*\{\s*d\s*([a-zA-Z])\s*\}\s*\{\s*d\s*([a-zA-Z])\s*\}""")
    private val OP_DERIV_N_REGEX = Regex("""\\frac\{\s*d\s*\^\s*\{?\s*(\d+)\s*\}?\s*\}\{\s*d\s*([a-zA-Zα-ωΑ-Ω]|\\[a-zA-Z]+)\s*\^\s*\{?\s*\d+\s*\}?\s*\}""")
    private val OP_DERIV_1_REGEX = Regex("""\\frac\{\s*d\s*\}\{\s*d\s*([a-zA-Zα-ωΑ-Ω]|\\[a-zA-Z]+)\s*\}""")
}
