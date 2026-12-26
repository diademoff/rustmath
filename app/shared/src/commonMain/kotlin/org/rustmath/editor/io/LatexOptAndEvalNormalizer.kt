package org.rustmath.editor.io

/**
 * Normalizes optimization operators (`\max_S`, `\min_S`, `\arg\min`, `\arg\max`, `max2`, `min2`),
 * finite products / conditional sums (`\prod`, `\sum_{\substack{...}}`, `\bigcup`),
 * and inline evaluation bars (`\left.expr\right|_{...}`).
 */
internal object LatexOptAndEvalNormalizer {
    private val SIMPLE_EVAL_BAR_BINDING = Regex("""^[A-Za-z](?:_\d+)?\s*=\s*[^=<>≤≥≠]+$""")
    private val EVAL_SPACE_MACRO = Regex("""\\(?:quad|qquad|[,;:!\s])""")
    private val PROD_REGEX = Regex("""\\prod\s*_\s*\{\s*([A-Za-z])\s*=\s*([^{}]+)}\s*\^\s*(?:\{([^{}]+)}|(\d+))""")
    private val RIGHT_BAR_REGEX = Regex("""\\right\|\s*_""")

    fun isPlainEvalBar(s: String): Boolean {
        val barIdx = s.indexOf("\\right|_")
        if (barIdx < 0 || !s.startsWith("\\left.")) return false
        if (s.indexOf("\\right|_", barIdx + 8) >= 0) return false
        val (sub, afterSub) = readLatexArg(s, skipWs(s, barIdx + 8)) ?: return false
        if (afterSub != s.length || sub.contains("\\substack") || sub.contains("\\begin{")) return false
        val cleaned = EVAL_SPACE_MACRO.replace(sub, " ")
        val clauses = LatexSetLogicHelpers.splitTopLevel(cleaned, ',')
        return clauses.isNotEmpty() && clauses.all { SIMPLE_EVAL_BAR_BINDING.matches(it.trim()) }
    }

    fun rewriteInlineEvalBars(input: String, norm: (String) -> String): String {
        if (!input.contains("\\left.") || !input.contains("\\right|")) return input
        if (isPlainEvalBar(input.trim())) return input
        var s = input
        repeat(8) {
            val m = RIGHT_BAR_REGEX.find(s) ?: return s
            val barIdx = m.range.first
            val leftIdx = s.lastIndexOf("\\left.", barIdx)
            if (leftIdx < 0) return s
            val (sub, afterSub) = readLatexArg(s, skipWs(s, m.range.last + 1)) ?: return s
            val body = s.substring(leftIdx + 6, barIdx).trim()
            val rep = " eval_where({$body}, {${norm(sub)}}) "
            s = s.substring(0, leftIdx) + rep + s.substring(afterSub)
        }
        return s
    }

    fun rewriteOptOperators(input: String, norm: (String) -> String): String {
        var s = input
        val cmds = listOf("\\argmin" to "opt_argmin", "\\argmax" to "opt_argmax", "\\min" to "opt_min", "\\max" to "opt_max")
        repeat(32) {
            // Rewrite right-to-left (innermost-out) so `\min_b \max_x |...|` nests cleanly.
            val next = rewriteRightmostOpt(s, cmds, norm) ?: return s
            s = next
        }
        return s
    }

    private fun rewriteRightmostOpt(s: String, cmds: List<Pair<String, String>>, norm: (String) -> String): String? {
        val candidates = mutableListOf<Triple<Int, String, String>>()
        for ((cmd, fn) in cmds) {
            var pos = s.length
            while (pos > 0) {
                val idx = s.lastIndexOf(cmd, pos - 1)
                if (idx < 0) break
                val end = idx + cmd.length
                if (end >= s.length || !s[end].isLetter()) {
                    candidates.add(Triple(idx, cmd, fn))
                }
                pos = idx
            }
        }
        candidates.sortByDescending { it.first }
        for ((idx, cmd, fn) in candidates) {
            val afterCmd = skipWs(s, idx + cmd.length)
            if (afterCmd < s.length) {
                tryRewriteOptAt(s, idx, afterCmd, cmd, fn, norm)?.let { return it }
            }
        }
        return null
    }

    private fun tryRewriteOptAt(
        s: String,
        idx: Int,
        afterCmd: Int,
        cmd: String,
        fn: String,
        norm: (String) -> String,
    ): String? {
        if (s[afterCmd] == '_') {
            val (sub, afterSub) = readLatexArg(s, skipWs(s, afterCmd + 1)) ?: return null
            val (body, afterBody) = readOptBody(s, skipWs(s, afterSub))
            if (body.isEmpty()) return null
            return s.substring(0, idx) + " $fn({${norm(sub)}}, {${norm(body)}}) " + s.substring(afterBody)
        }
        if (s.startsWith("set_builder(", afterCmd) || s.startsWith("set_list(", afterCmd)) {
            val openIdx = s.indexOf('(', afterCmd)
            val closeIdx = matchingCloseParen(s, openIdx)
            if (closeIdx > openIdx) {
                val setExpr = s.substring(afterCmd, closeIdx + 1)
                return s.substring(0, idx) + " $fn({$setExpr}) " + s.substring(closeIdx + 1)
            }
        }
        if (cmd == "\\max" || cmd == "\\min") {
            val isLeft = s.startsWith("\\left(", afterCmd)
            val openIdx = if (isLeft) afterCmd + 5 else afterCmd
            val closeIdx = matchingCloseParen(s, openIdx)
            if (closeIdx > openIdx) {
                val endInner = if (isLeft && s.substring(0, closeIdx).endsWith("\\right")) closeIdx - 6 else closeIdx
                val parts = LatexSetLogicHelpers.splitTopLevel(s.substring(openIdx + 1, endInner), ',')
                if (parts.size >= 2) {
                    val binFn = if (cmd == "\\max") "max2" else "min2"
                    val rendered = parts.joinToString(", ") { "{${norm(it)}}" }
                    return s.substring(0, idx) + " $binFn($rendered) " + s.substring(closeIdx + 1)
                }
            }
        }
        return null
    }

    fun rewriteProductsAndCondSums(input: String, norm: (String) -> String): String {
        var s = input
        while (true) {
            val m = PROD_REGEX.find(s) ?: break
            val v = m.groupValues[1]
            val lo = m.groupValues[2].trim()
            val hi = m.groupValues[3].ifEmpty { m.groupValues[4] }.trim()
            val (body, afterBody) = readOptBody(s, skipWs(s, m.range.last + 1))
            if (body.isEmpty()) break
            s = s.substring(0, m.range.first) + " prod_def($v, {$lo}, {$hi}, {$body}) " + s.substring(afterBody)
        }
        for (macro in listOf("\\sum", "\\prod", "\\bigcup")) {
            var pos = 0
            while (pos < s.length) {
                val idx = s.indexOf(macro, pos)
                if (idx < 0) break
                val after = skipWs(s, idx + macro.length)
                if (after < s.length && s[after] == '_') {
                    val (sub, afterSub) = readLatexArg(s, skipWs(s, after + 1)) ?: break
                    val hasSup = skipWs(s, afterSub).let { it < s.length && s[it] == '^' }
                    val isCond = macro == "\\bigcup" || (!hasSup && (
                        sub.contains("\\in") || sub.contains("\\substack") || sub.contains("\\begin{cases}") ||
                            LatexSetLogicHelpers.hasRelationCmd(sub) || sub.contains("\\nmid") || sub.contains("\\mid")
                        ))
                    if (isCond) {
                        val (body, afterBody) = readOptBody(s, skipWs(s, afterSub))
                        if (body.isNotEmpty()) {
                            val fn = when (macro) {
                                "\\bigcup" -> "set_union"
                                "\\prod" -> "prod_cond"
                                else -> "sum_cond"
                            }
                            val subNorm = normalizeCondSubscript(sub, norm)
                            val rep = " $fn({$subNorm}, {${norm(body)}}) "
                            s = s.substring(0, idx) + rep + s.substring(afterBody)
                            pos = idx + rep.length
                            continue
                        }
                    }
                }
                pos = idx + macro.length
            }
        }
        return s
    }

    private fun normalizeCondSubscript(sub: String, norm: (String) -> String): String {
        val expanded = expandSubstack(sub)
        val midHit = LatexSetLogicHelpers.findTopLevelCommand(expanded, listOf("\\mid"))
        if (midHit != null) {
            val lhs = expanded.substring(0, midHit.first).trim()
            val rhs = expanded.substring(midHit.first + 4).trim()
            if (lhs.isNotEmpty() && rhs.isNotEmpty() &&
                LatexLogicInfixHelpers.isLeadingRelationalOrLogical(rhs)
            ) {
                return "set_builder({${norm(lhs)}}, {${norm(rhs)}})"
            }
        }
        return norm(expanded)
    }

    fun expandSubstack(input: String): String {
        var s = input
        while (true) {
            val idx = s.indexOf("\\substack")
            if (idx < 0) break
            val open = skipWs(s, idx + 9)
            if (open >= s.length || s[open] != '{') break
            val close = findClosingBrace(s, open + 1)
            if (close < 0) break
            val inner = s.substring(open + 1, close).trim()
            s = s.substring(0, idx) + "\\begin{cases} $inner \\end{cases}" + s.substring(close + 1)
        }
        return s
    }

    fun readOptBody(s: String, start: Int): Pair<String, Int> {
        if (start >= s.length) return "" to start
        if (s.startsWith("\\left(", start)) {
            val close = matchingCloseParen(s, start + 5)
            if (close > start + 5) {
                val endInner = if (s.substring(0, close).endsWith("\\right")) close - 6 else close
                return s.substring(start + 6, endInner).trim() to (close + 1)
            }
        }
        if (s[start] == '(') {
            val close = matchingCloseParen(s, start)
            if (close > start) return s.substring(start + 1, close).trim() to (close + 1)
        }
        var p = 0
        var b = 0
        var k = 0
        var i = start
        while (i < s.length) {
            if (p == 0 && b == 0 && k == 0) {
                if (s[i] in ",;=<>≤≥≠") break
                if (s.startsWith("\\end{", i) || s.startsWith("\\\\", i) ||
                    s.startsWith("\\right)", i) || s.startsWith("\\right]", i) || s.startsWith("\\right\\}", i) ||
                    startsWithCmd(s, i, "\\le") || startsWithCmd(s, i, "\\ge") ||
                    startsWithCmd(s, i, "\\leqslant") || startsWithCmd(s, i, "\\geqslant") ||
                    startsWithCmd(s, i, "\\ne") || startsWithCmd(s, i, "\\neq") ||
                    startsWithCmd(s, i, "\\quad") || startsWithCmd(s, i, "\\qquad") ||
                    startsWithCmd(s, i, "\\land") || startsWithCmd(s, i, "\\lor") ||
                    startsWithCmd(s, i, "\\implies") || startsWithCmd(s, i, "\\Rightarrow") ||
                    startsWithCmd(s, i, "\\iff") || startsWithCmd(s, i, "\\Leftrightarrow")
                ) break
            }
            when (s[i]) {
                '(' -> p++
                ')' -> if (p > 0) p-- else break
                '{' -> if (i == 0 || s[i - 1] != '\\') b++
                '}' -> if (i == 0 || s[i - 1] != '\\') { if (b > 0) b-- else break }
                '[' -> k++
                ']' -> if (k > 0) k-- else break
            }
            i++
        }
        return s.substring(start, i).trim() to i
    }

    private fun startsWithCmd(s: String, idx: Int, cmd: String): Boolean =
        s.startsWith(cmd, idx) && (idx + cmd.length >= s.length || !s[idx + cmd.length].isLetter())

    fun readLatexArg(s: String, start: Int): Pair<String, Int>? {
        if (start >= s.length) return null
        if (s[start] == '{') {
            val close = findClosingBrace(s, start + 1)
            if (close < 0) return null
            return s.substring(start + 1, close).trim() to (close + 1)
        }
        return s[start].toString() to (start + 1)
    }

    fun findClosingBrace(s: String, from: Int): Int {
        var depth = 1
        var i = from
        while (i < s.length) {
            if (s[i] == '{' && (i == 0 || s[i - 1] != '\\')) depth++
            else if (s[i] == '}' && (i == 0 || s[i - 1] != '\\') && --depth == 0) return i
            i++
        }
        return -1
    }

    fun matchingCloseParen(s: String, openIdx: Int): Int {
        var depth = 0
        for (i in openIdx until s.length) {
            when (s[i]) {
                '(' -> depth++
                ')' -> if (--depth == 0) return i
            }
        }
        return -1
    }

    fun skipWs(s: String, start: Int): Int {
        var i = start
        while (i < s.length && s[i].isWhitespace()) i++
        return i
    }

    /** Applies cosmetic LaTeX rewrites for competition algebra before structural parsing. */
    fun preprocessCosmetics(input: String): String {
        var s = input
        s = s.replace("\\limits", "")
            .replace("\\middle|", "\\mid")
            .replace("\\left\\{", "\\{")
            .replace("\\right\\}", "\\}")
            .replace("\\ldots", "0")
            .replace("\\dots", "0")
            .replace("\\varnothing", " set_empty(0) ")
            .replace("\\operatorname{Area}", "area_of")
            .replace("\\operatorname{length}", "length_of")
            .replace("\\mathbf{1}", "ind_rel")
        s = Regex("""\\operatorname\s*\{\s*len\s*}(?![A-Za-z])""").replace(s, "length_of")
        s = LatexNumericNormalizer.normalizeBracedSubscripts(s)
        s = Regex("""([A-Za-z])_([A-Za-z])(\d)""").replace(s, "$1_$2 $3")
        s = Regex("""\\operatorname\*\s*\{\s*arg(?:\\,|\s)*min\s*}""").replace(s, Regex.escapeReplacement("\\argmin"))
        s = Regex("""\\operatorname\*\s*\{\s*arg(?:\\,|\s)*max\s*}""").replace(s, Regex.escapeReplacement("\\argmax"))
        s = Regex("""\\arg(?:\\,|\s)*\\min(?![A-Za-z])""").replace(s, Regex.escapeReplacement("\\argmin"))
        s = Regex("""\\arg(?:\\,|\s)*\\max(?![A-Za-z])""").replace(s, Regex.escapeReplacement("\\argmax"))
        s = Regex("""\\mathbb\s*\{\s*R\s*}\s*\^\s*(?:\{\s*2\s*}|2)""").replace(s, " set_R2(0) ")
        s = Regex("""\\mathbb\s*\{\s*Z\s*}\s*\^\s*(?:\{\s*2\s*}|2)""").replace(s, " set_Z2(0) ")
        s = Regex("""\\mathbb\s*\{\s*Z\s*}\s*_\s*\{\s*\\ge\s*0\s*}""").replace(s, " set_Z0(0) ")
        s = Regex("""\\mathbb\s*\{\s*Z\s*}\s*_\s*\{\s*>\s*0\s*}""").replace(s, " set_N(0) ")
        s = Regex("""\\mathbb\s*\{\s*R\s*}""").replace(s, " set_R(0) ")
        s = Regex("""\\mathbb\s*\{\s*Z\s*}""").replace(s, " set_Z(0) ")
        s = Regex("""\\mathbb\s*\{\s*N\s*}""").replace(s, " set_N(0) ")
        s = Regex("""\\mathbb\s*\{\s*Q\s*}""").replace(s, " set_Q(0) ")
        s = Regex("""X_\{\\mathrm\{ext}}""").replace(s, "X_0")
        s = Regex("""X_\{\\mathrm\{crit}}""").replace(s, "X_1")
        s = Regex("""x_\{\\mathrm\{crit}}""").replace(s, "x_0")
        s = Regex("""([A-Za-z])_\{\\max}""").replace(s, "$1_M")
        s = Regex("""([A-Za-z])_\{\\min}""").replace(s, "$1_m")
        s = Regex("""([A-Za-z])_\*""").replace(s, "$1_0")
        s = Regex("""([A-Za-z])_\{([a-z][+-]\d+)}""").replace(s, "seq_at($1, {$2})")
        s = Regex("""\\det\s*\(\s*([A-Za-z0-9_]+)\s*,\s*([A-Za-z0-9_]+)\s*\)""").replace(s, "det(tuple_expr({$1}, {$2}))")
        s = Regex("""\\#\\operatorname\{ext\}_\{([^{}]+)}\s*\(([^()]+)\)""").replace(s, "ext_count({$2}, {$1})")
        s = rewriteDoubleIntegralArea(s)
        return s
    }

    private fun rewriteDoubleIntegralArea(input: String): String {
        if (!input.contains("\\iint")) return input
        var s = input
        while (true) {
            val idx = s.indexOf("\\iint")
            if (idx < 0) break
            val after = skipWs(s, idx + 5)
            if (after >= s.length || s[after] != '_') break
            val (cond, afterCond) = readLatexArg(s, skipWs(s, after + 1)) ?: break
            val tail = Regex("""^\s*dx(?:\s|\\,)*dy""").find(s.substring(afterCond))
            val end = if (tail != null) afterCond + tail.range.last + 1 else afterCond
            s = s.substring(0, idx) + " area_of({$cond}) " + s.substring(end)
        }
        return s
    }
}
