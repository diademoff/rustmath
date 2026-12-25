package org.rustmath.editor.io

/**
 * Normalizes school/competition algebra LaTeX idioms before and after command
 * normalization: polynomial degree (`\deg`, `\deg_x`), polynomial remainder
 * (`\operatorname{rem}`), root-set equalities (`\{r_1, r_2\} = \{x \mid P=0\}`),
 * unbraced adjacent powers (`a^mb^n`), monomial `\div` divisors, chained
 * equalities (`e_1 = e_2 = ... = e_k`), and trailing point bindings (`expr, x=8, y=32`).
 */
internal object LatexAlgebraNormalizer {
    private val ROOT_SET_EQ = Regex(
        """^\\\{\s*([\s\S]+?)\s*\\\}\s*=\s*\\\{\s*([A-Za-z](?:_\d+)?)\s*\\mid\s*([\s\S]+?)\s*\\\}$""",
    )
    private val POLY_REM_CMD = Regex("""\\operatorname\s*\{\s*rem\s*\}\s*\(""")
    private val UNBRACED_VAR_POW = Regex("""(?<=[A-Za-z0-9})\]]\^)(?!(?:pi|inf|infty|sin|cos|tan|cot|sec|csc|ln|log|exp|sqrt|abs|alpha|beta|theta|phi|varphi|vartheta)\b)([A-Za-z])(?=[A-Za-z](?!\s*\())""")
    private val DIV_CMD = Regex("""\\div(?![A-Za-z])""")
    private val ASSIGN_CLAUSE = Regex("""^([A-Za-z](?:_\d+)?)\s*=\s*([^=<>≤≥≠]+)$""")
    val ALL_SPECIAL_WIRE_CALLS = setOf(
        "eval_at", "compare_real", "union_ineq", "poly_deg", "poly_rem", "chain_eq", "set_eq",
    ) + LatexCompetitionNormalizer.WIRE_CALLS

    fun unwrapProtocolCalls(protocol: String): String {
        var s = protocol
        for (name in ALL_SPECIAL_WIRE_CALLS) {
            s = s.replace("function({$name},", "$name(")
        }
        return s
    }

    /** Runs right after delimiter stripping and before layout/command rewrites. */
    fun normalizeBeforeCommands(input: String): String {
        var s = input.trim()
        if (s.isEmpty()) return s
        normalizeRootSetEq(s)?.let { return it }
        if (s.contains("\\deg")) {
            s = normalizePolyDeg(s)
        }
        if (s.contains("\\operatorname")) {
            s = POLY_REM_CMD.replace(s, "poly_rem(")
        }
        if (s.contains('^')) {
            s = normalizeUnbracedPowers(s)
        }
        if (s.contains("\\div")) {
            s = groupLatexDivMonomials(s)
        }
        return s
    }

    /** Runs after command normalization and trailing assumptions normalization. */
    fun normalizeAfterCommands(input: String): String {
        val s = input.trim()
        if (s.isEmpty() || s.contains("system(") || ALL_SPECIAL_WIRE_CALLS.any { s.contains("$it(") }) {
            return s
        }
        normalizeTrailingBindings(s)?.let { return it }
        normalizeChainedEq(s)?.let { return it }
        return s
    }

    private fun normalizeRootSetEq(input: String): String? {
        val m = ROOT_SET_EQ.matchEntire(input) ?: return null
        val roots = splitTopLevelCommas(m.groupValues[1])
        val variable = m.groupValues[2].trim()
        val cond = m.groupValues[3].trim()
        if (roots.isEmpty() || cond.isEmpty()) return null
        val eqIdx = findTopLevelEq(cond)
        if (eqIdx <= 0 || eqIdx >= cond.lastIndex) return null
        val lhs = cond.substring(0, eqIdx).trim()
        val rhs = cond.substring(eqIdx + 1).trim()
        if (lhs.isEmpty() || rhs.isEmpty()) return null
        val rootArgs = roots.joinToString(", ") { "{$it}" }
        return "set_eq({$variable}, {$lhs}, {$rhs}, $rootArgs)"
    }

    private fun findTopLevelEq(s: String): Int {
        var p = 0
        var b = 0
        var k = 0
        for (i in s.indices) {
            when (s[i]) {
                '(' -> p++
                ')' -> if (p > 0) p--
                '{' -> b++
                '}' -> if (b > 0) b--
                '[' -> k++
                ']' -> if (k > 0) k--
                '=' -> if (p == 0 && b == 0 && k == 0) return i
            }
        }
        return -1
    }

    private fun normalizePolyDeg(input: String): String {
        val trimmed = input.trim()
        val unwrapped = unwrapOuterLatexParens(trimmed)
        if (unwrapped != null && unwrapped.contains("\\deg")) {
            val parts = splitTopLevelCommas(unwrapped)
            if (parts.size >= 2) {
                val parsed = parts.map { parseSingleDeg(it) }
                if (parsed.all { it != null && it.first != null }) {
                    val polys = parsed.map { it!!.second }.toSet()
                    if (polys.size == 1) {
                        val vars = parsed.joinToString(", ") { it!!.first!! }
                        return "poly_deg({${polys.single()}}, $vars)"
                    }
                }
            }
        }
        parseSingleDeg(trimmed)?.let { (variable, poly) ->
            return if (variable == null) "poly_deg({$poly})" else "poly_deg({$poly}, $variable)"
        }
        return input
    }

    private fun parseSingleDeg(raw: String): Pair<String?, String>? {
        val s = raw.trim()
        if (!s.startsWith("\\deg") || (s.length > 4 && s[4].isLetter())) return null
        var idx = skipWs(s, 4)
        var variable: String? = null
        if (idx < s.length && s[idx] == '_') {
            idx = skipWs(s, idx + 1)
            if (idx < s.length && s[idx] == '{') {
                val close = matchingClose(s, idx, '{', '}')
                if (close < 0) return null
                variable = s.substring(idx + 1, close).trim()
                idx = skipWs(s, close + 1)
            } else if (idx < s.length && s[idx].isLetter()) {
                variable = s[idx].toString()
                idx = skipWs(s, idx + 1)
            } else {
                return null
            }
        }
        val body = unwrapOuterLatexParens(s.substring(idx).trim()) ?: return null
        if (body.isEmpty()) return null
        return variable to body
    }

    private fun unwrapOuterLatexParens(raw: String): String? {
        var s = raw.trim()
        if (s.startsWith("\\left(") && s.endsWith("\\right)")) {
            val inner = s.substring(6, s.length - 7).trim()
            if (balancedParens(inner)) return inner
        }
        if (s.startsWith('(') && s.endsWith(')') && matchingClose(s, 0, '(', ')') == s.lastIndex) {
            return s.substring(1, s.lastIndex).trim()
        }
        return null
    }

    private fun balancedParens(s: String): Boolean {
        var d = 0
        for (c in s) {
            if (c == '(') d++
            else if (c == ')' && --d < 0) return false
        }
        return d == 0
    }

    private fun normalizeUnbracedPowers(input: String): String {
        var s = input
        repeat(8) {
            val next = UNBRACED_VAR_POW.replace(s) { m -> "{${m.groupValues[1]}}" }
            if (next == s) return s
            s = next
        }
        return s
    }

    /** Wraps unparenthesized monomial divisors after `\div` (`4\sqrt{6} \div 2\sqrt{3}` -> `... \div (2\sqrt{3})`). */
    private fun groupLatexDivMonomials(input: String): String {
        val sb = StringBuilder(input.length + 16)
        var i = 0
        while (i < input.length) {
            val m = DIV_CMD.find(input, i)
            if (m == null) {
                sb.append(input, i, input.length)
                break
            }
            sb.append(input, i, m.range.last + 1)
            val rhsStart = skipWs(input, m.range.last + 1)
            val rhsEnd = scanDivMonomialEnd(input, rhsStart)
            if (rhsEnd > rhsStart) {
                val rhs = input.substring(rhsStart, rhsEnd).trim()
                val alreadyGrouped = rhs.startsWith('(') || rhs.startsWith("\\left(")
                val looksCompound = !alreadyGrouped && hasMultipleMonomialFactors(rhs)
                if (looksCompound) {
                    sb.append(" (").append(rhs).append(')')
                    i = rhsEnd
                    continue
                }
            }
            i = m.range.last + 1
        }
        return sb.toString()
    }

    private fun scanDivMonomialEnd(s: String, start: Int): Int {
        var j = start
        if (j >= s.length || s[j] == '(' || s.startsWith("\\left(", j)) return start
        if (s[j] == '+' || s[j] == '-') j = skipWs(s, j + 1)
        var factors = 0
        while (j < s.length) {
            val c = s[j]
            when {
                c.isDigit() -> {
                    while (j < s.length && (s[j].isDigit() || s[j] == '.')) j++
                    factors++
                }
                c.isLetter() -> {
                    j++
                    factors++
                }
                c == '\\' -> {
                    var cmdEnd = j + 1
                    while (cmdEnd < s.length && s[cmdEnd].isLetter()) cmdEnd++
                    val cmd = s.substring(j + 1, cmdEnd)
                    if (cmd == "frac") {
                        val a1 = skipWs(s, cmdEnd)
                        val c1 = if (a1 < s.length && s[a1] == '{') matchingClose(s, a1, '{', '}') else -1
                        val a2 = if (c1 >= 0) skipWs(s, c1 + 1) else -1
                        val c2 = if (a2 in s.indices && s[a2] == '{') matchingClose(s, a2, '{', '}') else -1
                        if (c2 < 0) break
                        j = c2 + 1
                        factors++
                    } else if (cmd == "sqrt") {
                        var cur = skipWs(s, cmdEnd)
                        if (cur < s.length && s[cur] == '[') {
                            val cb = matchingClose(s, cur, '[', ']')
                            if (cb < 0) break
                            cur = skipWs(s, cb + 1)
                        }
                        if (cur >= s.length || s[cur] != '{') break
                        val cr = matchingClose(s, cur, '{', '}')
                        if (cr < 0) break
                        j = cr + 1
                        factors++
                    } else if (cmd in setOf("pi", "i", "e")) {
                        j = cmdEnd
                        factors++
                    } else {
                        break
                    }
                }
                c == '^' || c == '_' -> {
                    val argStart = skipWs(s, j + 1)
                    if (argStart >= s.length) break
                    j = when (s[argStart]) {
                        '{' -> {
                            val cl = matchingClose(s, argStart, '{', '}')
                            if (cl < 0) return start else cl + 1
                        }
                        '-', '+' -> {
                            val next = skipWs(s, argStart + 1)
                            if (next < s.length && s[next] == '{') {
                                val cl = matchingClose(s, next, '{', '}')
                                if (cl < 0) return start else cl + 1
                            } else if (next < s.length) next + 1 else break
                        }
                        else -> argStart + 1
                    }
                }
                c.isWhitespace() -> {
                    val next = skipWs(s, j)
                    if (next >= s.length || s[next] in "+-−=<>≤≥≠,;)/]}(" || s.startsWith("\\div", next) || s.startsWith("\\times", next) || s.startsWith("\\cdot", next)) {
                        break
                    }
                    j = next
                }
                else -> break
            }
        }
        return if (factors >= 2) j else start
    }

    private fun hasMultipleMonomialFactors(rhs: String): Boolean {
        if (rhs.isEmpty()) return false
        if (rhs.contains("\\sqrt") || rhs.contains("\\frac")) return true
        val letters = rhs.count { it.isLetter() }
        val digits = rhs.count { it.isDigit() }
        return (letters >= 1 && digits >= 1) || letters >= 2
    }

    private fun normalizeTrailingBindings(input: String): String? {
        if (!input.contains(',') || !input.contains('=')) return null
        val parts = splitTopLevelCommas(input)
        if (parts.size < 2) return null
        val head = parts.first()
        if (listOf("=", "<", ">", "≤", "≥", "≠").any { head.contains(it) }) return null
        val bindings = mutableListOf<Pair<String, String>>()
        for (clause in parts.drop(1)) {
            val m = ASSIGN_CLAUSE.matchEntire(clause.trim()) ?: return null
            val v = m.groupValues[1].trim()
            val rhs = m.groupValues[2].trim()
            if (rhs.isEmpty()) return null
            bindings.add(v to rhs)
        }
        val flat = bindings.joinToString(", ") { (v, rhs) -> "$v, {$rhs}" }
        return "eval_at({$head}, $flat)"
    }

    private fun normalizeChainedEq(input: String): String? {
        if (!input.contains('=') || listOf("<", ">", "≤", "≥", "≠").any { input.contains(it) }) return null
        val eqPositions = mutableListOf<Int>()
        var p = 0
        var b = 0
        var k = 0
        for (i in input.indices) {
            when (input[i]) {
                '(' -> p++
                ')' -> if (p > 0) p--
                '{' -> b++
                '}' -> if (b > 0) b--
                '[' -> k++
                ']' -> if (k > 0) k--
                '=' -> if (p == 0 && b == 0 && k == 0) eqPositions.add(i)
            }
        }
        if (eqPositions.size < 2) return null
        val parts = mutableListOf<String>()
        var start = 0
        for (pos in eqPositions) {
            val seg = input.substring(start, pos).trim()
            if (seg.isEmpty()) return null
            parts.add(seg)
            start = pos + 1
        }
        val tail = input.substring(start).trim()
        if (tail.isEmpty()) return null
        parts.add(tail)
        return "chain_eq(${parts.joinToString(", ") { "{$it}" }})"
    }

    internal fun splitTopLevelCommas(input: String): List<String> {
        val out = mutableListOf<String>()
        var p = 0
        var b = 0
        var k = 0
        var start = 0
        for (i in input.indices) {
            when (input[i]) {
                '(' -> p++
                ')' -> if (p > 0) p--
                '{' -> b++
                '}' -> if (b > 0) b--
                '[' -> k++
                ']' -> if (k > 0) k--
                ',' -> if (p == 0 && b == 0 && k == 0) {
                    out.add(input.substring(start, i).trim())
                    start = i + 1
                }
            }
        }
        out.add(input.substring(start).trim())
        return out.filter { it.isNotEmpty() }
    }

    private fun matchingClose(s: String, openIdx: Int, open: Char, close: Char): Int {
        var depth = 0
        for (i in openIdx until s.length) {
            when (s[i]) {
                open -> depth++
                close -> if (--depth == 0) return i
            }
        }
        return -1
    }

    private fun skipWs(s: String, start: Int): Int {
        var i = start
        while (i < s.length && s[i].isWhitespace()) i++
        return i
    }
}
