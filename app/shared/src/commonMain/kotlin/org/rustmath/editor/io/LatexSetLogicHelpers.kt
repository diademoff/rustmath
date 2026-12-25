package org.rustmath.editor.io

/**
 * Balanced-delimiter scanning, interval rewriting, set-builder/cardinality rewriting,
 * and binary set/logic infix rewriting used by [LatexCompetitionNormalizer].
 */
internal object LatexSetLogicHelpers {
    private val STRICT_SET_PREFIX = Regex(
        """(?:\\in|\\notin|\\subseteq|\\supseteq|\\subset|\\supset|\\cup|\\cap|\\setminus)\s*$""",
    )
    private val EQ_SET_PREFIX = Regex("""(?:=|≠|\\ne|\\neq)\s*$""")
    private val SET_FOLLOW_PREFIX = Regex("""^\s*(?:\\subseteq|\\supseteq|\\subset|\\supset|\\cup|\\cap|\\setminus)(?![A-Za-z])""")
    private val RELATION_CMD_REGEX = Regex(
        """\\(?:le|ge|leqslant|geqslant|ne|neq|in|notin|subset|subseteq|supset|supseteq|equiv|nmid|gtrless)(?![A-Za-z])""",
    )
    private val QUANT_KEYWORDS = listOf("\\forall", "\\nexists", "\\exists!", "\\exists")

    fun hasRelationCmd(s: String): Boolean = RELATION_CMD_REGEX.containsMatchIn(s)

    fun hasRelationOrIn(s: String): Boolean =
        s.any { it in "=<>≤≥≠" } || s.contains("!=") || hasRelationCmd(s) ||
            s.contains("set_in(") || s.contains("set_notin(") || s.contains("set_subset(") ||
            s.contains("set_supset(") || s.contains("implies_rel(") || s.contains("iff_rel(") ||
            s.contains("and_rel(") || s.contains("or_rel(") || s.contains("mod_equiv(") ||
            s.contains("not_divides(")

    fun hasTopLevelRelation(s: String): Boolean {
        val t = s.trim()
        if (t.isEmpty()) return false
        var p = 0
        var b = 0
        var k = 0
        var i = 0
        while (i < t.length) {
            if (t.startsWith("\\begin{", i)) {
                val end = skipCasesEnv(t, i)
                if (end > i) { i = end; continue }
            }
            when (t[i]) {
                '(' -> p++
                ')' -> if (p > 0) p--
                '{' -> b++
                '}' -> if (b > 0) b--
                '[' -> k++
                ']' -> if (k > 0) k--
                else -> if (p == 0 && b == 0 && k == 0) {
                    if (t[i] in "=<>≤≥≠" || t.startsWith("!=", i)) return true
                    if (t[i] == '\\' && RELATION_CMD_REGEX.matchesAt(t, i)) return true
                }
            }
            i++
        }
        return listOf("set_in(", "set_notin(", "set_subset(", "set_supset(", "implies_rel(", "iff_rel(", "and_rel(", "or_rel(", "mod_equiv(", "not_divides(")
            .any { t.startsWith(it) }
    }

    /** Splits a `\begin{cases}` row on top-level commas when every part is a relation. */
    fun splitRelationRowCommas(rawRow: String): List<String> {
        val cleaned = rawRow.replace("&", " ").trim().trimEnd(',', ';').trim()
        if (cleaned.isEmpty()) return emptyList()
        if (!cleaned.contains(',') || cleaned.contains("\\forall") || cleaned.contains("\\exists") ||
            cleaned.contains("set_builder(") || cleaned.contains("card_set(") || cleaned.contains("opt_")
        ) {
            return listOf(rewriteParenTuples(cleaned))
        }
        val parts = splitTopLevel(cleaned, ',')
        val split = if (parts.size >= 2 && parts.all(::hasRelationOrIn)) parts else listOf(cleaned)
        return split.map(::rewriteParenTuples)
    }

    /** Rewrites balanced `\lfloor ... \rfloor` and `\left\lfloor ... \right\rfloor` to `floor(...)`. */
    fun rewriteFloorCeil(input: String): String {
        var s = input
        for ((l, r, fn) in listOf(
            Triple("\\left\\lfloor", "\\right\\rfloor", "floor"),
            Triple("\\lfloor", "\\rfloor", "floor"),
            Triple("\\left\\lceil", "\\right\\rceil", "ceil"),
            Triple("\\lceil", "\\rceil", "ceil"),
        )) {
            while (true) {
                val close = s.indexOf(r)
                if (close < 0) break
                val open = s.lastIndexOf(l, close)
                if (open < 0) break
                val inner = s.substring(open + l.length, close).trim()
                s = s.substring(0, open) + " $fn($inner) " + s.substring(close + r.length)
            }
        }
        return s
    }

    /** Rewrites `\vec{u}` -> `v_u`, `\vec{0}` -> `0`, `\angle(...)`, and vector coordinate tuples. */
    fun rewriteVectorsAndAngles(input: String): String {
        var s = input
        s = Regex("""\\vec\s*\{\s*0\s*}""").replace(s, " 0 ")
        s = Regex("""\\vec\s*\{\s*([A-Za-z])\s*}""").replace(s) { m -> " v_${m.groupValues[1]} " }
        s = Regex("""\\angle\s*(?:\\left)?\(""").replace(s, "angle_vec(")
        return s
    }

    /** Rewrites bare coordinate tuples `(a, b)` / `\left(a, b\right)` not preceded by a function call into `tuple_expr`. */
    fun rewriteParenTuples(input: String): String {
        val sb = StringBuilder(input.length + 16)
        var i = 0
        while (i < input.length) {
            val isLeft = input.startsWith("\\left(", i)
            if ((isLeft || input[i] == '(') && !isPrecededByIdent(sb)) {
                val openIdx = if (isLeft) i + 5 else i
                val close = LatexOptAndEvalNormalizer.matchingCloseParen(input, openIdx)
                if (close > openIdx) {
                    val endInner = if (isLeft && input.substring(0, close).endsWith("\\right")) close - 6 else close
                    val inner = input.substring(openIdx + 1, endInner)
                    val parts = splitTopLevel(inner, ',')
                    if (parts.size >= 2 && parts.none(::hasTopLevelRelation) && !inner.contains("\\begin{")) {
                        val rendered = parts.joinToString(", ") { "{${rewriteParenTuples(it)}}" }
                        sb.append(" tuple_expr(").append(rendered).append(") ")
                        i = close + 1
                        continue
                    }
                }
            }
            sb.append(input[i++])
        }
        return sb.toString()
    }

    private fun isPrecededByIdent(sb: StringBuilder): Boolean {
        var j = sb.length - 1
        while (j >= 0 && sb[j].isWhitespace()) j--
        if (j < 0 || !(sb[j].isLetterOrDigit() || sb[j] == '_')) return false
        while (j >= 0 && (sb[j].isLetterOrDigit() || sb[j] == '_')) j--
        return j < 0 || sb[j] != '\\'
    }

    /** Rewrites `\#\{...\}`, `\left|\{...\}\right|`, `|\{...\}|`, and genuine sets `\{...\}` bottom-up. */
    fun rewriteSetsAndCardinality(input: String, normalizeBody: (String) -> String): String {
        var s = input
        for (step in 0 until 48) {
            val open = findInnermostBraceSet(s) ?: return s
            val close = findMatchingLatexBrace(s, open)
            if (close < 0) return s
            val inner = s.substring(open + 2, close).trim()
            val beforeOpen = s.substring(0, open)
            val trimmedBefore = beforeOpen.trimEnd()
            val afterClose = s.substring(close + 2)
            val trimmedAfter = afterClose.trimStart()
            val isCardHash = trimmedBefore.endsWith("\\#")
            val isCardLeftBar = trimmedBefore.endsWith("\\left|") && trimmedAfter.startsWith("\\right|")
            val isCardBar = !isCardLeftBar && trimmedBefore.endsWith("|") && trimmedAfter.startsWith("|")
            val isSetContext = isCardHash || isCardLeftBar || isCardBar ||
                findTopLevelSetBar(inner) >= 0 ||
                splitTopLevel(inner, ',').size >= 2 ||
                STRICT_SET_PREFIX.containsMatchIn(trimmedBefore) ||
                SET_FOLLOW_PREFIX.containsMatchIn(trimmedAfter) ||
                (EQ_SET_PREFIX.containsMatchIn(trimmedBefore) && !inner.contains('+')) ||
                trimmedBefore.endsWith("\\max") || trimmedBefore.endsWith("\\min")
            if (!isSetContext) {
                // Arithmetic grouping braces (e.g. `2a - \{-2a + [a + b]\}`) stay grouped parens.
                s = beforeOpen + "(" + inner + ")" + afterClose
                continue
            }
            val setCall = buildSetExpr(inner, normalizeBody)
            s = when {
                isCardHash -> s.substring(0, trimmedBefore.length - 2) + " card_set($setCall) " + afterClose
                isCardLeftBar -> {
                    val wsAfter = afterClose.length - trimmedAfter.length
                    s.substring(0, trimmedBefore.length - 6) + " card_set($setCall) " + afterClose.substring(wsAfter + 7)
                }
                isCardBar -> {
                    val wsAfter = afterClose.length - trimmedAfter.length
                    s.substring(0, trimmedBefore.length - 1) + " card_set($setCall) " + afterClose.substring(wsAfter + 1)
                }
                else -> beforeOpen + " $setCall " + afterClose
            }
        }
        return s
    }

    private fun buildSetExpr(inner: String, normalizeBody: (String) -> String): String {
        val barIdx = findTopLevelSetBar(inner)
        if (barIdx >= 0) {
            val sepLen = when {
                inner.startsWith("\\mid", barIdx) -> 4
                inner.startsWith("\\colon", barIdx) -> 6
                else -> 1
            }
            val head = normalizeBody(inner.substring(0, barIdx).trim())
            val cond = normalizeBody(inner.substring(barIdx + sepLen).trim())
            return "set_builder({$head}, {$cond})"
        }
        val items = splitTopLevel(inner, ',')
        if (items.isEmpty()) return "set_empty(0)"
        return "set_list(${items.joinToString(", ") { "{${normalizeBody(it)}}" }})"
    }

    /** Rewrites intervals `[a, b]`, `(a, b)`, `[a; b]` when preceded by a set/membership context. */
    fun rewriteIntervals(input: String): String {
        val sb = StringBuilder(input.length + 16)
        var i = 0
        while (i < input.length) {
            val isLeftDelim = input.startsWith("\\left(", i) || input.startsWith("\\left[", i)
            val openChar = when {
                isLeftDelim -> input[i + 5]
                input[i] == '[' || input[i] == '(' -> input[i]
                else -> '\u0000'
            }
            if (openChar != '\u0000' && !(openChar == '(' && isPrecededByIdent(sb))) {
                val prefix = sb.toString()
                val strictCtx = STRICT_SET_PREFIX.containsMatchIn(prefix)
                val eqSetCtx = EQ_SET_PREFIX.containsMatchIn(prefix) &&
                    (prefix.contains("set_builder(") || prefix.contains("set_list(") || prefix.contains("set_") ||
                        prefix.contains("\\{") || prefix.contains("\\}"))
                val parsed = readInterval(input, i, isLeftDelim, openChar)
                if (parsed != null) {
                    val afterInterval = input.substring(parsed.second)
                    val followSetCtx = SET_FOLLOW_PREFIX.containsMatchIn(afterInterval)
                    if (strictCtx || eqSetCtx || followSetCtx) {
                        sb.append(' ').append(parsed.first).append(' ')
                        i = parsed.second
                        continue
                    }
                }
            }
            sb.append(input[i++])
        }
        return sb.toString()
    }

    private fun readInterval(s: String, start: Int, isLeft: Boolean, openCh: Char): Pair<String, Int>? {
        val bodyStart = if (isLeft) start + 6 else start + 1
        var p = 0
        var b = 0
        var k = 0
        var i = bodyStart
        while (i < s.length) {
            when {
                s.startsWith("\\left(", i) || s.startsWith("\\left[", i) -> { p++; i += 6; continue }
                s.startsWith("\\right)", i) || s.startsWith("\\right]", i) -> {
                    if (p == 0 && b == 0 && k == 0) {
                        val closeCh = s[i + 6]
                        val built = buildIntervalCall(openCh, closeCh, s.substring(bodyStart, i).trim()) ?: return null
                        return built to (i + 7)
                    }
                    if (p > 0) p--
                    i += 7
                    continue
                }
                s[i] == '(' -> p++
                s[i] == '[' -> k++
                s[i] == '{' -> b++
                s[i] == '}' -> if (b > 0) b--
                s[i] == ')' || s[i] == ']' -> {
                    if (p == 0 && b == 0 && k == 0) {
                        val built = buildIntervalCall(openCh, s[i], s.substring(bodyStart, i).trim()) ?: return null
                        return built to (i + 1)
                    }
                    if (s[i] == ')' && p > 0) p--
                    if (s[i] == ']' && k > 0) k--
                }
            }
            i++
        }
        return null
    }

    private fun buildIntervalCall(openCh: Char, closeCh: Char, body: String): String? {
        val semi = splitTopLevel(body, ';')
        val parts = if (semi.size == 2) semi else splitTopLevel(body, ',')
        if (parts.size != 2) return null
        val fn = when {
            openCh == '[' && closeCh == ']' -> "interval_cc"
            openCh == '(' && closeCh == ')' -> "interval_oo"
            openCh == '[' && closeCh == ')' -> "interval_co"
            openCh == '(' && closeCh == ']' -> "interval_oc"
            else -> return null
        }
        return "$fn({${parts[0]}}, {${parts[1]}})"
    }

    /** Rewrites `A \equiv B \pmod{m}` into `mod_equiv({A}, {B}, {m})`. */
    fun rewriteModEquiv(input: String): String {
        if (!input.contains("\\equiv")) return input
        val m = Regex("""^([\s\S]+?)\\equiv([\s\S]+?)\\pmod\s*\{([^{}]+)}\s*$""").matchEntire(input.trim())
            ?: return input
        return "mod_equiv({${m.groupValues[1].trim()}}, {${m.groupValues[2].trim()}}, {${m.groupValues[3].trim()}})"
    }

    /** Strips balanced outer `(...)` or `\left(...\right)` around a logical/relational formula. */
    fun unwrapOuterParensIfRel(raw: String): String {
        val s = raw.trim()
        val inner = when {
            s.startsWith("\\left(") && s.endsWith("\\right)") &&
                LatexOptAndEvalNormalizer.matchingCloseParen(s, 5) == s.lastIndex ->
                s.substring(6, s.length - 7).trim()
            s.startsWith("(") && s.endsWith(")") &&
                LatexOptAndEvalNormalizer.matchingCloseParen(s, 0) == s.lastIndex ->
                s.substring(1, s.length - 1).trim()
            else -> return s
        }
        return if (hasRelationOrIn(inner) || inner.contains("\\forall") || inner.contains("\\exists") ||
            inner.contains("\\Rightarrow") || inner.contains("\\implies") || inner.contains("\\iff") ||
            inner.contains("\\Leftrightarrow") || inner.contains("\\land") || inner.contains("\\lor")
        ) inner else s
    }

    /** Rewrites top-level binary logic/set infix operators in precedence order. */
    fun rewriteBinaryInfix(input: String, recur: (String) -> String): String {
        val s = unwrapOuterParensIfRel(input)
        val tiers = listOf(
            listOf("\\colon" to "and_rel"),
            listOf("\\Leftrightarrow" to "iff_rel", "\\iff" to "iff_rel"),
            listOf("\\Rightarrow" to "implies_rel", "\\implies" to "implies_rel"),
            listOf("\\lor" to "or_rel", "\\vee" to "or_rel"),
            listOf("\\land" to "and_rel", "\\wedge" to "and_rel"),
            listOf(
                "\\subseteq" to "set_subset", "\\supseteq" to "set_supset",
                "\\subset" to "set_subset", "\\supset" to "set_supset",
                "\\notin" to "set_notin", "\\in" to "set_in",
                "\\gtrless" to "compare_real", "\\nmid" to "not_divides",
            ),
            listOf("\\cup" to "set_union", "\\cap" to "set_inter", "\\setminus" to "set_diff"),
        )
        for (tier in tiers) {
            val hit = findTopLevelCommand(s, tier.map { it.first })
            if (hit != null) {
                val (idx, cmd) = hit
                val fn = tier.first { it.first == cmd }.second
                val lhs = unwrapOuterParensIfRel(s.substring(0, idx).trim())
                val rhs = unwrapOuterParensIfRel(s.substring(idx + cmd.length).trim())
                if (lhs.isNotEmpty() && rhs.isNotEmpty()) {
                    return "$fn({${recur(lhs)}}, {${recur(rhs)}})"
                }
            }
        }
        return s
    }

    fun startsWithQuantifier(s: String, idx: Int): String? {
        for (q in QUANT_KEYWORDS) {
            if (s.startsWith(q, idx)) {
                val end = idx + q.length
                if (q.endsWith('!') || end >= s.length || !s[end].isLetter()) return q
            }
        }
        return null
    }

    fun findTopLevelCommand(s: String, cmds: List<String>): Pair<Int, String>? {
        var p = 0
        var b = 0
        var k = 0
        var i = 0
        while (i < s.length) {
            if (s.startsWith("\\begin{", i)) {
                val end = skipCasesEnv(s, i)
                if (end > i) { i = end; continue }
            }
            when (s[i]) {
                '(' -> p++
                ')' -> if (p > 0) p--
                '{' -> b++
                '}' -> if (b > 0) b--
                '[' -> k++
                ']' -> if (k > 0) k--
                '\\' -> if (p == 0 && b == 0 && k == 0) {
                    for (cmd in cmds) {
                        if (s.startsWith(cmd, i) && (i + cmd.length >= s.length || !s[i + cmd.length].isLetter())) {
                            return i to cmd
                        }
                    }
                }
            }
            i++
        }
        return null
    }

    fun skipCasesEnv(s: String, start: Int): Int {
        val nameEnd = s.indexOf('}', start + 7)
        if (nameEnd < 0) return start
        val env = s.substring(start + 7, nameEnd).trim()
        val endTag = "\\end{$env}"
        var depth = 1
        var i = nameEnd + 1
        while (i < s.length) {
            if (s.startsWith("\\begin{$env}", i)) { depth++; i += env.length + 8; continue }
            if (s.startsWith(endTag, i)) {
                depth--
                i += endTag.length
                if (depth == 0) return i
                continue
            }
            i++
        }
        return start
    }

    fun splitTopLevel(input: String, sep: Char): List<String> {
        val out = mutableListOf<String>()
        var p = 0
        var b = 0
        var k = 0
        var start = 0
        var i = 0
        while (i < input.length) {
            if (input.startsWith("\\begin{", i)) {
                val end = skipCasesEnv(input, i)
                if (end > i) { i = end; continue }
            }
            when (input[i]) {
                '(' -> p++
                ')' -> if (p > 0) p--
                '{' -> b++
                '}' -> if (b > 0) b--
                '[' -> k++
                ']' -> if (k > 0) k--
                sep -> if (p == 0 && b == 0 && k == 0 && (i == 0 || input[i - 1] != '\\')) {
                    out.add(input.substring(start, i).trim())
                    start = i + 1
                }
            }
            i++
        }
        out.add(input.substring(start).trim())
        return out.filter { it.isNotEmpty() }
    }

    private fun findInnermostBraceSet(s: String): Int? {
        var best = -1
        var i = 0
        while (i + 1 < s.length) {
            if (s[i] == '\\' && s[i + 1] == '{') best = i
            i++
        }
        return if (best >= 0) best else null
    }

    private fun findMatchingLatexBrace(s: String, openIdx: Int): Int {
        var depth = 0
        var i = openIdx
        while (i + 1 < s.length) {
            if (s[i] == '\\' && s[i + 1] == '{') { depth++; i += 2; continue }
            if (s[i] == '\\' && s[i + 1] == '}') {
                depth--
                if (depth == 0) return i
                i += 2
                continue
            }
            i++
        }
        return -1
    }

    private fun findTopLevelSetBar(s: String): Int {
        var p = 0
        var b = 0
        var k = 0
        var i = 0
        while (i < s.length) {
            if (s.startsWith("\\begin{", i)) {
                val end = skipCasesEnv(s, i)
                if (end > i) { i = end; continue }
            }
            when (s[i]) {
                '(' -> p++
                ')' -> if (p > 0) p--
                '{' -> b++
                '}' -> if (b > 0) b--
                '[' -> k++
                ']' -> if (k > 0) k--
                ':' -> if (p == 0 && b == 0 && k == 0) return i
                '\\' -> if (p == 0 && b == 0 && k == 0) {
                    if (s.startsWith("\\mid", i) && (i + 4 >= s.length || !s[i + 4].isLetter())) return i
                    if (s.startsWith("\\colon", i) && (i + 6 >= s.length || !s[i + 6].isLetter())) return i
                }
            }
            i++
        }
        return -1
    }
}
