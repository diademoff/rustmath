package org.rustmath.editor.io

/**
 * Prefix/trailing quantifier rewriting, multi-variable binder splitting and nesting
 * (`\exists x<0, y<0 \mid ...`, `\nexists x, y \in \mathbb{R} \mid ...`).
 */
internal object LatexQuantifierHelpers {
    private val IDENT_LIST_ITEM = Regex("""^[A-Za-zα-ωΑ-Ω](?:_\d+)?$""")
    private val BINDER_CONT_REGEX = Regex(
        """^[A-Za-zα-ωΑ-Ω](?:_\d+)?(?:\s|\\[,;\s])*(?:,|\\in|\\notin|\\mid|\\colon|:|\\;|\\left\(|\\left\[|\(|\\begin\{)""",
    )
    private val QUANT_CMD_LIST = listOf("\\forall", "\\exists", "\\nexists")
    private val BINDER_DISALLOWED = listOf(
        "\\mid", "\\begin{", "\\land", "\\lor", "\\wedge", "\\vee",
        "\\Rightarrow", "\\implies", "\\iff", "\\Leftrightarrow", "\\colon",
    )

    fun rewritePrefixQuantifier(input: String, norm: (String) -> String): String {
        val s = input.trim()
        val q = LatexSetLogicHelpers.startsWithQuantifier(s, 0) ?: return s
        val fn = quantifierFn(q)
        val after = stripLeadingClauseSep(s.substring(q.length))
        val split = splitQuantifierBinderAndBody(after) ?: return s
        return buildQuantifierCall(fn, split.first, split.second, norm)
    }

    fun rewriteTrailingQuantifier(input: String, norm: (String) -> String): String {
        val s = input.trim()
        if (LatexSetLogicHelpers.startsWithQuantifier(s, 0) != null) return s
        val hit = LatexSetLogicHelpers.findTopLevelCommand(s, QUANT_CMD_LIST) ?: return s
        val (idx, _) = hit
        val lhs = stripTrailingClauseSep(s.substring(0, idx))
        val rhs = s.substring(idx).trim()
        if (lhs.isEmpty() || lhs.endsWith("\\neg") ||
            LatexLogicInfixHelpers.TOP_LEVEL_LOGIC_CMDS.any { lhs.endsWith(it) }
        ) return s
        val q = LatexSetLogicHelpers.startsWithQuantifier(rhs, 0) ?: return s
        val afterQ = stripLeadingClauseSep(rhs.substring(q.length))
        if (splitQuantifierBinderAndBody(afterQ) == null) {
            return "${quantifierFn(q)}({${norm(afterQ)}}, {${norm(lhs)}})"
        }
        return s
    }

    private fun buildQuantifierCall(
        fn: String,
        rawBinder: String,
        rawBody: String,
        norm: (String) -> String,
    ): String {
        val body = norm(LatexLogicInfixHelpers.unwrapOuterParensIfRel(rawBody))
        val rawParts = LatexSetLogicHelpers.splitTopLevel(rawBinder, ',')
        if (rawParts.size >= 2) {
            val parts = rawParts.map(::stripLeadingClauseSep).filter { it.isNotEmpty() }
            buildMultiVarMembershipQuantifier(fn, parts, body, norm)?.let { return it }
            if (parts.size >= 2 && !parts.all { IDENT_LIST_ITEM.matches(it) } &&
                parts.all { IDENT_LIST_ITEM.matches(it) || isSingleVarBinderClause(it) }
            ) {
                var acc = body
                for (part in parts.asReversed()) {
                    acc = "$fn({${norm(part)}}, {$acc})"
                }
                return acc
            }
        }
        return "$fn({${norm(rawBinder)}}, {$body})"
    }

    private fun buildMultiVarMembershipQuantifier(
        fn: String,
        parts: List<String>,
        body: String,
        norm: (String) -> String,
    ): String? {
        if (parts.size < 2 || !parts.dropLast(1).all { IDENT_LIST_ITEM.matches(it) }) return null
        val last = parts.last()
        val hit = LatexSetLogicHelpers.findTopLevelCommand(last, listOf("\\in", "\\notin")) ?: return null
        val lastVar = stripLeadingClauseSep(last.substring(0, hit.first))
        val setPart = last.substring(hit.first + hit.second.length).trim()
        if (!IDENT_LIST_ITEM.matches(lastVar) || setPart.isEmpty()) return null
        val vars = parts.dropLast(1) + lastVar
        if (vars.size == 2 && hit.second == "\\in") {
            val prodSet = when (setPart) {
                "set_R(0)" -> "set_R2(0)"
                "set_Z(0)" -> "set_Z2(0)"
                else -> null
            }
            if (prodSet != null) {
                return "$fn({set_in({tuple_expr({${vars[0]}}, {${vars[1]}})}, {$prodSet})}, {$body})"
            }
        }
        var acc = body
        for (v in vars.asReversed()) {
            acc = "$fn({${norm("$v ${hit.second} $setPart")}}, {$acc})"
        }
        return acc
    }

    private fun quantifierFn(q: String): String = when (q) {
        "\\forall" -> "forall_rel"
        "\\exists!" -> "exists_uniq_rel"
        "\\nexists" -> "nexists_rel"
        else -> "exists_rel"
    }

    private fun splitQuantifierBinderAndBody(rest: String): Pair<String, String>? {
        val s = rest.trim()
        if (s.isEmpty()) return null
        splitQuantifierStrong(s)?.let { return it }
        splitQuantifierWeak(s)?.let { return it }
        // Pass 3: `\left(`/`\left[` (even adjacent), whitespace-preceded `(`/body macro after domain set.
        var p = 0
        var b = 0
        var k = 0
        var i = 0
        while (i < s.length) {
            if (p == 0 && b == 0 && k == 0 && s.startsWith("\\begin{", i)) {
                val end = LatexSetLogicHelpers.skipCasesEnv(s, i)
                if (end > i) { i = end; continue }
            }
            if (p == 0 && b == 0 && k == 0 && i > 0) {
                val prev = s[i - 1]
                val isLeftMacro = s.startsWith("\\left(", i) || s.startsWith("\\left[", i)
                val sepBefore = prev.isWhitespace() || prev == ';'
                val left = s.substring(0, i).trim().trimEnd(';', '\\').trim()
                val afterDomain = left.endsWith("set_R(0)") || left.endsWith("set_Z(0)") ||
                    left.endsWith("set_N(0)") || left.endsWith("set_R2(0)") || left.endsWith(")")
                val bodyStartMacro = sepBefore && afterDomain &&
                    (s.startsWith("\\log", i) || s.startsWith("\\ln", i) || s.startsWith("\\sin", i) ||
                        s.startsWith("\\cos", i) || s.startsWith("\\sqrt", i) || s[i] == '|')
                if (isLeftMacro || bodyStartMacro || (sepBefore && (s[i] == '(' || s[i] == '['))) {
                    val right = s.substring(i).trim()
                    if (left.isNotEmpty() && looksLikeBody(right)) return left to right
                }
            }
            when (s[i]) {
                '(' -> p++
                ')' -> if (p > 0) p--
                '{' -> b++
                '}' -> if (b > 0) b--
                '[' -> k++
                ']' -> if (k > 0) k--
            }
            i++
        }
        return null
    }

    /** Pass 1: explicit separators (`\mid`, `\colon`, `:`, nested quantifier, `\begin{cases}`). */
    private fun splitQuantifierStrong(s: String): Pair<String, String>? {
        var p = 0
        var b = 0
        var k = 0
        var i = 0
        while (i < s.length) {
            if (p == 0 && b == 0 && k == 0) {
                if (i > 0 && LatexSetLogicHelpers.startsWithQuantifier(s, i) != null) {
                    val left = s.substring(0, i).trim().trimEnd(',', ';', ':').trim()
                    if (isValidQuantifierBinder(left)) return left to s.substring(i).trim()
                }
                if (i > 0 && s.startsWith("\\begin{cases}", i)) {
                    val left = s.substring(0, i).trim().trimEnd(',', ';', ':').trim()
                    if (isValidQuantifierBinder(left)) return left to s.substring(i).trim()
                    val end = LatexSetLogicHelpers.skipCasesEnv(s, i)
                    if (end > i) { i = end; continue }
                }
                if (s.startsWith("\\colon", i) && (i + 6 >= s.length || !s[i + 6].isLetter())) {
                    val left = s.substring(0, i).trim()
                    val right = s.substring(i + 6).trim()
                    if (isValidQuantifierBinder(left) && right.isNotEmpty()) return left to right
                }
                if (s.startsWith("\\mid", i) && (i + 4 >= s.length || !s[i + 4].isLetter())) {
                    val left = s.substring(0, i).trim()
                    val right = s.substring(i + 4).trim()
                    if (isValidQuantifierBinder(left) && right.isNotEmpty() && looksLikeBody(right)) {
                        return left to right
                    }
                }
                if (s[i] == ':') {
                    val left = s.substring(0, i).trim()
                    val right = s.substring(i + 1).trim()
                    if (isValidQuantifierBinder(left) && right.isNotEmpty()) return left to right
                }
            }
            when (s[i]) {
                '(' -> p++
                ')' -> if (p > 0) p--
                '{' -> b++
                '}' -> if (b > 0) b--
                '[' -> k++
                ']' -> if (k > 0) k--
            }
            i++
        }
        return null
    }

    /** Pass 2: weak `;` and `,` separators when no strong separator binds the quantifier. */
    private fun splitQuantifierWeak(s: String): Pair<String, String>? {
        var p = 0
        var b = 0
        var k = 0
        var i = 0
        while (i < s.length) {
            if (p == 0 && b == 0 && k == 0 && s.startsWith("\\begin{", i)) {
                val end = LatexSetLogicHelpers.skipCasesEnv(s, i)
                if (end > i) { i = end; continue }
            }
            if (p == 0 && b == 0 && k == 0) {
                if (s[i] == ';' && i > 0 && s[i - 1] != '\\') {
                    val right = s.substring(i + 1).trim()
                    if (right.isNotEmpty()) return s.substring(0, i).trim() to right
                }
                if (s[i] == ',' && i > 0 && s[i - 1] != '\\') {
                    val left = s.substring(0, i).trim()
                    val right = stripLeadingClauseSep(s.substring(i + 1))
                    val binderOnlyVars = LatexSetLogicHelpers.splitTopLevel(left, ',')
                        .map(::stripLeadingClauseSep)
                        .all { IDENT_LIST_ITEM.matches(it) }
                    val rightContinuesBinder = binderOnlyVars && BINDER_CONT_REGEX.containsMatchIn(right)
                    if (!rightContinuesBinder && right.isNotEmpty() && looksLikeBody(right)) return left to right
                }
            }
            when (s[i]) {
                '(' -> p++
                ')' -> if (p > 0) p--
                '{' -> b++
                '}' -> if (b > 0) b--
                '[' -> k++
                ']' -> if (k > 0) k--
            }
            i++
        }
        return null
    }

    private fun isValidQuantifierBinder(rawLeft: String): Boolean {
        val s = stripLeadingClauseSep(rawLeft)
        if (s.isEmpty() || BINDER_DISALLOWED.any { s.contains(it) } || s.last() in "+-*/=<>≤≥≠") return false
        val parts = LatexSetLogicHelpers.splitTopLevel(s, ',')
            .map(::stripLeadingClauseSep)
            .filter { it.isNotEmpty() }
        if (parts.isEmpty()) return false
        if (parts.size == 1) {
            return IDENT_LIST_ITEM.matches(parts[0]) ||
                parts[0].startsWith("tuple_expr(") ||
                isSingleVarBinderClause(parts[0])
        }
        if (parts.dropLast(1).all { IDENT_LIST_ITEM.matches(it) } && isSingleVarBinderClause(parts.last())) {
            return true
        }
        return parts.all { IDENT_LIST_ITEM.matches(it) || isSingleVarBinderClause(it) }
    }

    private fun isSingleVarBinderClause(raw: String): Boolean {
        val s = stripLeadingClauseSep(raw)
        if (s.isEmpty() || BINDER_DISALLOWED.any { s.contains(it) } || s.last() in "+-*/=<>≤≥≠") return false
        return LatexSetLogicHelpers.hasRelationOrIn(s)
    }

    private fun looksLikeBody(s: String): Boolean =
        LatexSetLogicHelpers.hasRelationOrIn(s) || s.contains("\\Rightarrow") || s.contains("\\implies") ||
            s.contains("\\iff") || s.contains("\\Leftrightarrow") || s.contains("\\begin{cases}") ||
            LatexLogicInfixHelpers.hasLatexToken(s, "\\mid")

    fun stripLeadingClauseSep(rest: String): String {
        var s = rest.trim()
        while (true) {
            val next = when {
                s.startsWith(",") -> s.substring(1)
                s.startsWith("\\quad") -> s.substring(5)
                s.startsWith("\\qquad") -> s.substring(6)
                s.startsWith("\\ ") -> s.substring(2)
                s.startsWith("\\,") || s.startsWith("\\;") || s.startsWith("\\:") || s.startsWith("\\!") -> s.substring(2)
                else -> break
            }.trim()
            s = next
        }
        return s
    }

    private fun stripTrailingClauseSep(text: String): String {
        var s = text.trim()
        while (true) {
            val next = when {
                s.endsWith(",") || s.endsWith(";") -> s.dropLast(1)
                s.endsWith("\\quad") -> s.dropLast(5)
                s.endsWith("\\qquad") -> s.dropLast(6)
                s.endsWith("\\ ") || s.endsWith("\\,") || s.endsWith("\\;") ||
                    s.endsWith("\\:") || s.endsWith("\\!") -> s.dropLast(2)
                else -> break
            }.trim()
            s = next
        }
        return s
    }
}
