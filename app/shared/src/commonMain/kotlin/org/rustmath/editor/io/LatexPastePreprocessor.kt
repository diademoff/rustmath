package org.rustmath.editor.io

/**
 * Normalizes textbook and web LaTeX snippets (delimiters, environments, absolute bars,
 * mixed fractions, commands, and regional separators) before [TextToAstParser] parses them.
 */
internal object LatexPastePreprocessor {
    fun preprocess(raw: String): String {
        var s = stripMathDelimiters(raw.trim())
        if (s.isEmpty()) return s
        s = LatexAlgebraNormalizer.normalizeBeforeCommands(s)
        s = LatexCompetitionNormalizer.normalize(s)
        s = stripLayoutMacros(s)
        s = LatexAssumptionsNormalizer.normalizeBeforeCommands(s)
        s = LatexNumericNormalizer.normalizeBracedSubscripts(s)
        s = LatexNumericNormalizer.normalizeRepeatingDecimals(s)
        s = LatexBoundaries.normalize(s)
        // Calculus body scans must stop at a relation even when written as a macro.
        s = RELATION_REGEX.replace(s) { COMMAND_REPLACEMENTS.getValue(it.groupValues[1]) }
        s = normalizeEnvironments(s)
        s = normalizeAbsoluteBars(s)
        s = LatexNumericNormalizer.normalizeGroupingBrackets(s)
        s = LatexOperatorNormalizer.normalize(s)
        s = LatexNumericNormalizer.normalizeCommaIvpOde(s)
        s = normalizeVectorProducts(s)
        s = normalizeLatexCommands(s)
        s = normalizeRegionalSeparators(s)
        s = LatexAssumptionsNormalizer.normalizeTrailingAssumptions(s)
        s = LatexAlgebraNormalizer.normalizeAfterCommands(s)
        s = LatexNumericNormalizer.normalizeInfixMod(s)
        s = normalizeMixedFractions(s)
        return s.trim()
    }

    private fun stripMathDelimiters(input: String): String {
        var s = input
        while (true) {
            val next = when {
                s.startsWith("$$") && s.endsWith("$$") && s.length >= 4 -> s.substring(2, s.length - 2).trim()
                s.startsWith("$") && s.endsWith("$") && s.length >= 2 && s.indexOf('$', 1) == s.lastIndex ->
                    s.substring(1, s.length - 1).trim()
                s.startsWith("\\[") && s.endsWith("\\]") && s.length >= 4 -> s.substring(2, s.length - 2).trim()
                s.startsWith("\\(") && s.endsWith("\\)") && s.length >= 4 -> s.substring(2, s.length - 2).trim()
                else -> break
            }
            s = next
        }
        return s
    }

    private fun stripLayoutMacros(input: String): String {
        var s = input
            .replace("\\dfrac", "\\frac")
            .replace("\\tfrac", "\\frac")
            .replace("\\cfrac", "\\frac")
            .replace("\\mathrm{d}", "d")
            .replace("\\text{d}", "d")
            .replace("\\operatorname{", "\\opwrap{")
        s = OPWRAP_REGEX.replace(s) { m -> m.groupValues[1].trim() }
        s = DEGREE_CMD_REGEX.replace(s, "°")
        s = LAYOUT_MACRO_REGEX.replace(s, " ")
        s = SPACING_CMD_REGEX.replace(s, " ")
        return s
    }

    private fun normalizeEnvironments(input: String): String {
        if (!input.contains("\\begin{")) return input
        var s = input
        while (true) {
            // Consume inner matrices before an enclosing alignment can split their rows.
            val start = s.lastIndexOf("\\begin{")
            if (start < 0) break
            val nameEnd = s.indexOf('}', start + 7)
            if (nameEnd < 0) break
            val env = s.substring(start + 7, nameEnd).trim()
            val endTag = "\\end{$env}"
            val end = s.indexOf(endTag, nameEnd + 1)
            if (end < 0) break
            val body = s.substring(nameEnd + 1, end).trim()
            val replacement = when (env) {
                "cases", "dcases", "rcases", "aligned", "align", "align*", "gathered", "gather" ->
                    convertCasesEnv(body, env)
                "pmatrix", "bmatrix", "Bmatrix", "matrix", "smallmatrix" ->
                    convertMatrixEnv(body, asDet = false)
                "vmatrix", "Vmatrix" -> convertMatrixEnv(body, asDet = true)
                else -> body
            }
            s = s.substring(0, start) + " $replacement " + s.substring(end + endTag.length)
        }
        return s
    }

    private fun convertCasesEnv(body: String, env: String): String {
        val rows = body.split("\\\\")
            .flatMap(LatexSetLogicHelpers::splitRelationRowCommas)
            .filter { it.isNotEmpty() }
        if (rows.isEmpty()) return ""
        if (rows.size == 1 && !env.endsWith("cases")) return rows.single()
        val system = rows.joinToString(", ") { "{$it}" }
        return LatexOperatorNormalizer.odeDerivatives("system($system)", explicitVariable = true)
    }

    private fun convertMatrixEnv(body: String, asDet: Boolean): String {
        val rows = body.split("\\\\")
            .map { it.trim() }
            .filter { it.isNotEmpty() }
            .map { row -> "mat_row(${row.split("&").joinToString(", ") { it.trim() }})" }
        val mat = "mat(${rows.joinToString(", ")})"
        return if (asDet) "det($mat)" else mat
    }

    private fun normalizeAbsoluteBars(input: String): String {
        var s = input
        while (true) {
            val rightIdx = s.indexOf("\\right|")
            if (rightIdx < 0) break
            val leftIdx = s.lastIndexOf("\\left|", rightIdx)
            if (leftIdx < 0) break
            val inner = s.substring(leftIdx + 6, rightIdx).trim()
            val sep = if (leftIdx > 0 && s[leftIdx - 1].isLetterOrDigit()) " " else ""
            s = s.substring(0, leftIdx) + sep + "abs($inner)" + s.substring(rightIdx + 7)
        }
        s = DELIMITER_MACRO_REGEX.replace(s, "")
        val out = StringBuilder(s.length + 8)
        var absDepth = 0
        var lastBarOpened = true
        for (i in s.indices) {
            val ch = s[i]
            if (ch == '|') {
                val prev = (i - 1 downTo 0).firstOrNull { !s[it].isWhitespace() }?.let { s[it] }
                val shouldOpen = when {
                    absDepth == 0 -> true
                    prev == '|' -> lastBarOpened
                    else -> prev == null || prev in "([{+-*/=<>≤≥≠·−^,;:"
                }
                if (shouldOpen) {
                    if (out.isNotEmpty() && out.last().isLetterOrDigit()) out.append(' ')
                    out.append("abs(")
                    absDepth++
                    lastBarOpened = true
                } else {
                    out.append(')')
                    absDepth--
                    lastBarOpened = false
                }
            } else {
                out.append(ch)
            }
        }
        return if (absDepth > 0) s else out.toString()
    }

    private fun normalizeMixedFractions(input: String): String =
        MIXED_FRAC_REGEX.replace(input) { m ->
            var i = m.range.first - 1
            while (i >= 0 && input[i].isWhitespace()) i--
            if (i >= 0 && input[i] in "+-−") {
                i--
                while (i >= 0 && input[i].isWhitespace()) i--
            }
            if (i >= 0 && input[i] in "^_") m.value
            else "mfrac(${m.groupValues[1]}, ${m.groupValues[2]}, ${m.groupValues[3]})"
        }

    /**
     * Rewrites `\times` and `\cdot` into explicit `cross(u, v)` / `dot(u, v)` calls ONLY
     * when BOTH operands are genuine vector expressions (never scalar calls like `det(...)`,
     * `abs(...)`, `dot(...)`, scalars like `2`, or 2D `m x n` matrices).
     */
    private fun normalizeVectorProducts(input: String): String {
        if (!input.contains("mat(") || (!input.contains("\\times") && !input.contains("\\cdot"))) {
            return input
        }
        var s = input
        val limit = (s.length / 4).coerceIn(16, 128)
        repeat(limit) {
            val next = rewriteOneVectorProduct(s, "\\times", "cross")
                ?: rewriteOneVectorProduct(s, "\\cdot", "dot")
                ?: return s
            s = next
        }
        return s
    }

    private fun rewriteOneVectorProduct(s: String, op: String, fnName: String): String? {
        var searchFrom = 0
        while (searchFrom < s.length) {
            val opIdx = s.indexOf(op, searchFrom)
            if (opIdx < 0) return null
            val opEnd = opIdx + op.length
            if (!isCommandAt(s, opIdx, op)) {
                searchFrom = opEnd
                continue
            }
            val leftStart = scanVectorOperandLeft(s, opIdx)
            val rightEnd = scanVectorOperandRight(s, opEnd)
            val lhs = s.substring(leftStart, opIdx).trim()
            val rhs = s.substring(opEnd, rightEnd).trim()
            val lk = vectorOperandKind(lhs)
            val rk = vectorOperandKind(rhs)
            val compatible = lk != 0 && rk != 0 && !(fnName == "dot" && lk == 2 && rk == 1)
            if (compatible) {
                val sep = if (leftStart > 0 && s[leftStart - 1].isLetterOrDigit()) " " else ""
                return s.substring(0, leftStart) + sep + "$fnName($lhs, $rhs)" + s.substring(rightEnd)
            }
            searchFrom = opEnd
        }
        return null
    }

    private fun isCommandAt(s: String, idx: Int, op: String): Boolean {
        if (!s.startsWith(op, idx)) return false
        val end = idx + op.length
        return end >= s.length || !s[end].isLetter()
    }

    /** Returns `1` for row vector (`1xN`), `2` for column vector (`Nx1`), `3` for compound/`cross`, `0` otherwise. */
    private fun vectorOperandKind(raw: String): Int {
        var s = raw.trim()
        var unwrapSteps = 0
        while (unwrapSteps < 16 && s.length >= 2 && s.first() == '(' && matchingCloseParen(s, 0) == s.lastIndex) {
            s = s.substring(1, s.lastIndex).trim()
            unwrapSteps++
        }
        if (s.isEmpty()) return 0
        if (isOuterCall(s, "det") || isOuterCall(s, "abs") || isOuterCall(s, "dot")) return 0
        if (isOuterCall(s, "cross")) return 3
        if (isOuterCall(s, "mat")) return matVectorKind(s)
        // Compound linear combination (e.g. `2 mat(...) - 3 mat(...)` or `u \times w`):
        // must contain at least one 1D `mat(` or `cross(` not wrapped in `det`/`abs`/`dot`.
        return if (containsTopLevelVector(s)) 3 else 0
    }

    private fun isOuterCall(s: String, name: String): Boolean {
        if (!s.startsWith("$name(")) return false
        return matchingCloseParen(s, name.length) == s.lastIndex
    }

    private fun matVectorKind(matCall: String): Int {
        val inner = matCall.substring(4, matCall.lastIndex)
        var depth = 0
        var rows = 0
        var maxCols = 0
        var i = 0
        while (i < inner.length) {
            if (depth == 0 && inner.startsWith("mat_row(", i)) {
                rows++
                val close = matchingCloseParen(inner, i + 7)
                if (close < 0) return 0
                val rowBody = inner.substring(i + 8, close)
                val cols = countTopLevelCommas(rowBody) + 1
                if (cols > maxCols) maxCols = cols
                i = close + 1
                continue
            }
            when (inner[i]) {
                '(' -> depth++
                ')' -> if (depth > 0) depth--
            }
            i++
        }
        return when {
            rows == 1 && maxCols >= 2 -> 1
            rows >= 2 && maxCols == 1 -> 2
            else -> 0
        }
    }

    private fun countTopLevelCommas(s: String): Int {
        var depth = 0
        var count = 0
        for (ch in s) {
            when (ch) {
                '(', '[', '{' -> depth++
                ')', ']', '}' -> if (depth > 0) depth--
                ',' -> if (depth == 0) count++
            }
        }
        return count
    }

    private fun containsTopLevelVector(s: String): Boolean {
        var i = 0
        while (i < s.length) {
            val skipCall = listOf("det(", "abs(", "dot(").firstOrNull { s.startsWith(it, i) && (i == 0 || !s[i - 1].isLetterOrDigit()) }
            if (skipCall != null) {
                val close = matchingCloseParen(s, i + skipCall.length - 1)
                i = if (close >= 0) close + 1 else s.length
                continue
            }
            if (s.startsWith("cross(", i) && (i == 0 || !s[i - 1].isLetterOrDigit())) return true
            if (s.startsWith("mat(", i) && (i == 0 || !s[i - 1].isLetterOrDigit())) {
                val close = matchingCloseParen(s, i + 3)
                if (close >= 0 && matVectorKind(s.substring(i, close + 1)) != 0) return true
                i = if (close >= 0) close + 1 else s.length
                continue
            }
            i++
        }
        return false
    }

    private fun matchingCloseParen(s: String, openIdx: Int): Int {
        var depth = 0
        for (i in openIdx until s.length) {
            when (s[i]) {
                '(' -> depth++
                ')' -> {
                    depth--
                    if (depth == 0) return i
                }
            }
        }
        return -1
    }

    private fun scanVectorOperandLeft(s: String, opIdx: Int): Int {
        var i = opIdx - 1
        while (i >= 0 && s[i].isWhitespace()) i--
        var depth = 0
        while (i >= 0) {
            when (s[i]) {
                ')', ']', '}' -> depth++
                '(', '[', '{' -> {
                    if (depth == 0) return i + 1
                    depth--
                }
                '+', '-', '=', '<', '>', ',' -> if (depth == 0) return i + 1
            }
            if (depth == 0 && s[i] == '\\') {
                if (isCommandAt(s, i, "\\times")) return i + 6
                if (isCommandAt(s, i, "\\cdot")) return i + 5
            }
            i--
        }
        return 0
    }

    private fun scanVectorOperandRight(s: String, opEnd: Int): Int {
        var i = opEnd
        while (i < s.length && s[i].isWhitespace()) i++
        if (i < s.length && (s[i] == '+' || s[i] == '-')) i++
        var depth = 0
        while (i < s.length) {
            when (s[i]) {
                '(', '[', '{' -> depth++
                ')', ']', '}' -> {
                    if (depth == 0) return i
                    depth--
                }
                '+', '-', '=', '<', '>', ',' -> if (depth == 0) return i
                '\\' -> if (depth == 0 && (isCommandAt(s, i, "\\times") || isCommandAt(s, i, "\\cdot"))) return i
            }
            i++
        }
        return s.length
    }

    private fun normalizeLatexCommands(input: String): String {
        val sb = StringBuilder(input.length)
        var i = 0
        while (i < input.length) {
            if (input[i] != '\\') {
                sb.append(input[i++])
                continue
            }
            if (i + 1 < input.length && input[i + 1] == '%') {
                sb.append('%')
                i += 2
                continue
            }
            var j = i + 1
            while (j < input.length && input[j].isLetter()) j++
            val cmd = input.substring(i + 1, j)
            val mapped = COMMAND_REPLACEMENTS[cmd]
            when {
                mapped != null -> {
                    if (mapped.first().isLetter() && sb.isNotEmpty() && sb.last().isLetterOrDigit()) sb.append(' ')
                    sb.append(mapped)
                }
                cmd in PRESERVED_BACKSLASH_CMDS -> sb.append('\\').append(cmd)
                cmd in FUNC_COMMANDS -> {
                    if (sb.isNotEmpty() && sb.last().isLetterOrDigit()) sb.append(' ')
                    sb.append(FUNC_RENAME[cmd] ?: cmd)
                    if (j < input.length && (input[j].isLetterOrDigit() || input[j] == '\\')) sb.append(' ')
                }
                else -> sb.append('\\').append(cmd)
            }
            i = j
        }
        return sb.toString()
    }

    private fun normalizeRegionalSeparators(input: String): String {
        val withDiv = COLON_DIV_REGEX.replace(input) { m -> "${m.groupValues[1]} ÷ ${m.groupValues[2]}" }
        val sb = StringBuilder(withDiv.length)
        val parenCallStack = ArrayDeque<Boolean>()
        for (i in withDiv.indices) {
            val ch = withDiv[i]
            when {
                ch == '(' -> {
                    parenCallStack.addLast(precedingIdent(withDiv, i) in MULTI_ARG_CALLS)
                    sb.append(ch)
                }
                ch == ')' -> {
                    if (parenCallStack.isNotEmpty()) parenCallStack.removeLast()
                    sb.append(ch)
                }
                ch == ',' && parenCallStack.lastOrNull() != true &&
                    i > 0 && withDiv[i - 1].isDigit() &&
                    i + 1 < withDiv.length && withDiv[i + 1].isDigit() -> sb.append('.')
                else -> sb.append(ch)
            }
        }
        return sb.toString()
    }

    private fun precedingIdent(text: String, openParenIdx: Int): String {
        var end = openParenIdx
        while (end > 0 && text[end - 1].isWhitespace()) end--
        var start = end
        while (start > 0 && (text[start - 1].isLetterOrDigit() || text[start - 1] == '_')) start--
        return text.substring(start, end)
    }

    private val OPWRAP_REGEX = Regex("""\\opwrap\{([^}]*)\}""")
    private val DEGREE_CMD_REGEX = Regex("""\^\s*\{\s*\\circ\s*\}|\^\s*\\circ\b|\\degree\b""")
    private val LAYOUT_MACRO_REGEX = Regex("""\\(?:displaystyle|textstyle|scriptstyle|scriptscriptstyle|qquad|quad|Bigl|Bigr|Big|bigl|bigr|big|biggl|biggr|bigg|Bigg)\b""")
    private val RELATION_REGEX = Regex("""\\([lg]e(?:q(?:slant)?)?|neq?)(?![a-zA-Z])""")
    private val DELIMITER_MACRO_REGEX = Regex("""\\(?:left|right)(?![a-zA-Z])""")
    private val SPACING_CMD_REGEX = Regex("""(?<!\\)\\[,;:! ]""")
    private val MIXED_FRAC_REGEX = Regex("""(?<![\p{L}\d.])(\d+)\s*\\frac\s*\{\s*(\d+)\s*\}\s*\{\s*(\d+)\s*\}""")
    private val COLON_DIV_REGEX = Regex("""([0-9a-zA-Z)\]}])\s*:\s*([0-9a-zA-Z(\[\\{])""")

    private val PRESERVED_BACKSLASH_CMDS = setOf("frac", "sqrt", "pi", "e", "i", "infty", "inf", "int")

    private val FUNC_COMMANDS = setOf(
        "sin", "cos", "tan", "cot", "sec", "csc",
        "arcsin", "arccos", "arctan", "arccot",
        "sinh", "cosh", "tanh", "coth", "sech", "csch",
        "ln", "log", "exp", "det", "gcd", "lcm",
        "tg", "ctg", "arctg", "arcctg", "lg", "Re", "Im",
    )

    private val FUNC_RENAME = mapOf(
        "arcsin" to "asin",
        "arccos" to "acos",
        "arctan" to "atan",
        "arccot" to "acot",
        "arcsec" to "asec",
        "arccsc" to "acsc",
        "arctg" to "atan",
        "arcctg" to "acot",
        "tg" to "tan",
        "ctg" to "cot",
        "lg" to "log10",
        "Re" to "real",
        "Im" to "imag",
    )

    private val GREEK_COMMANDS = mapOf(
        "alpha" to "α", "beta" to "β", "gamma" to "γ", "delta" to "δ",
        "epsilon" to "ε", "varepsilon" to "ε", "zeta" to "ζ", "eta" to "η",
        "theta" to "θ", "vartheta" to "θ", "iota" to "ι", "kappa" to "κ",
        "lambda" to "λ", "mu" to "μ", "nu" to "ν", "xi" to "ξ",
        "rho" to "ρ", "varrho" to "ρ", "sigma" to "σ", "varsigma" to "ς", "tau" to "τ",
        "upsilon" to "υ", "phi" to "φ", "varphi" to "φ", "chi" to "χ",
        "psi" to "ψ", "omega" to "ω",
        "Gamma" to "Γ", "Delta" to "Δ", "Theta" to "Θ", "Lambda" to "Λ",
        "Xi" to "Ξ", "Pi" to "Π", "Sigma" to "Σ", "Upsilon" to "Υ", "Phi" to "Φ",
        "Psi" to "Ψ", "Omega" to "Ω",
    )

    private val COMMAND_REPLACEMENTS = GREEK_COMMANDS + mapOf(
        "cdot" to "·", "times" to "·", "ast" to "·", "div" to "÷",
        "le" to "≤", "leq" to "≤", "leqslant" to "≤",
        "ge" to "≥", "geq" to "≥", "geqslant" to "≥",
        "ne" to "≠", "neq" to "≠", "pm" to "±", "mp" to "∓",
        "bmod" to " mod ", "mod" to " mod ",
    )

    internal fun greekSymbol(cmd: String): String? = GREEK_COMMANDS[cmd]

    private val MULTI_ARG_CALLS = setOf(
        "gcd", "lcm", "mod", "log", "choose", "permutation", "polydiv",
        "taylor", "maclaurin", "grad", "laplace", "ilaplace",
        "system", "mat", "mat_row", "dot", "cross", "frac", "mfrac", "root",
        "lim", "lim_left", "lim_right", "integral", "integral_def",
        "sigma_def", "derivation_diff", "nderivation_diff", "eval_at", "compare_real", "union_ineq",
        "poly_deg", "poly_rem", "chain_eq", "set_eq",
    ) + LatexCompetitionNormalizer.WIRE_CALLS
}
