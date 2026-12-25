package org.rustmath.editor.io

/**
 * Normalizes competition algebra and first-order parametric LaTeX idioms:
 * quantifiers (`\forall`, `\exists`, `\exists!`, `\nexists`), set-builders and
 * cardinality (`\#\{...\}`, `|\{...\}|`), optimization (`\max_S`, `\min_S`,
 * `\arg\min`, `\arg\max`), intervals (`[a; b]`), logical connectives, modular
 * congruences, constrained evaluation (`\begin{cases}...\end{cases}, expr`),
 * and inline evaluation bars (`\left.expr\right|_{\substack{...}}`).
 */
internal object LatexCompetitionNormalizer {
    val WIRE_CALLS = setOf(
        "opt_max", "opt_min", "opt_argmax", "opt_argmin", "max2", "min2",
        "forall_rel", "exists_rel", "exists_uniq_rel", "nexists_rel",
        "implies_rel", "iff_rel", "and_rel", "or_rel", "not_rel",
        "set_builder", "set_list", "card_set", "set_subset", "set_supset",
        "set_in", "set_notin", "set_union", "set_inter", "set_diff",
        "set_R", "set_R2", "set_Z", "set_Z2", "set_Z0", "set_N", "set_Q", "set_empty",
        "interval_cc", "interval_oo", "interval_co", "interval_oc",
        "mod_equiv", "not_divides", "eval_where", "tuple_expr",
        "prod_def", "prod_cond", "sum_cond", "angle_vec", "area_of", "ind_rel", "seq_at",
        "length_of", "ext_count",
    )

    private val TRIGGERS = listOf(
        "\\forall", "\\exists", "\\nexists", "\\#", "\\subseteq", "\\supseteq",
        "\\subset", "\\supset", "\\in", "\\notin", "\\mathbb", "\\varnothing",
        "\\max", "\\min", "\\operatorname*", "\\arg", "\\implies", "\\Leftrightarrow",
        "\\iff", "\\neg", "\\wedge", "\\vee", "\\equiv", "\\pmod", "\\lfloor",
        "\\lceil", "\\prod", "\\substack", "\\vec", "\\angle", "\\gtrless",
        "\\nmid", "\\bigcup", "\\mathbf", "\\middle", "\\limits", "\\iint", "_*",
    )

    private val MIN_MAX_INEQ_TOP = Regex("""^\\(?:min|max)\s*\([\s\S]+\)\s*(?:\\le|\\ge|\\leqslant|\\geqslant|≤|≥|<|>)\s*[\s\S]+$""")
    private val SIMPLE_ASSIGN = Regex("""^[A-Za-z](?:_\d+)?\s*=\s*[^=<>≤≥≠]+$""")
    private val IDENT_LIST_ITEM = Regex("""^[A-Za-zα-ωΑ-Ω](?:_\d+)?$""")

    fun hasTrigger(input: String): Boolean {
        val trimmed = input.trim()
        if (MIN_MAX_INEQ_TOP.matches(trimmed)) return false
        return TRIGGERS.any { hasLatexToken(trimmed, it) } ||
            hasSetBraceTrigger(trimmed) ||
            hasBareSemicolon(trimmed) ||
            hasTrailingAfterCases(trimmed) ||
            hasTopLevelMultiClauseComma(trimmed) ||
            (trimmed.contains("\\left.") && trimmed.contains("\\right|") && !LatexOptAndEvalNormalizer.isPlainEvalBar(trimmed))
    }

    private fun hasLatexToken(s: String, token: String): Boolean {
        if (!token.endsWith('*') && token.last().isLetter()) {
            var pos = 0
            while (pos < s.length) {
                val idx = s.indexOf(token, pos)
                if (idx < 0) return false
                val end = idx + token.length
                if (end >= s.length || !s[end].isLetter()) return true
                pos = end
            }
            return false
        }
        return s.contains(token)
    }

    private fun hasSetBraceTrigger(s: String): Boolean =
        s.contains("\\{") && (s.contains("\\mid") || s.contains("\\colon") || s.contains("\\cup") || s.contains("\\cap"))

    private fun hasBareSemicolon(s: String): Boolean {
        for (i in s.indices) {
            if (s[i] == ';' && (i == 0 || s[i - 1] != '\\')) return true
        }
        return false
    }

    private fun hasTopLevelMultiClauseComma(s: String): Boolean {
        if (!s.contains(',') || (s.startsWith('{') && s.endsWith('}'))) return false
        val parts = LatexSetLogicHelpers.splitTopLevel(s, ',')
        if (parts.size < 2) return false
        // Preserve plain bare `x<y,z<2` unless there is an equation, LaTeX markup, or 3+ clauses.
        if (parts.size == 2 && !s.contains('\\') && !s.contains('=')) return false
        // Preserve implicit derivative `\frac{dy}{dx}, F(x,y)=0` and ODE IVP comma forms.
        if (parts[0].trim().startsWith("\\frac{d") || parts[0].contains("'") || parts[0].contains("′")) return false
        // Leave `expr, x=1, y=2` for `LatexAlgebraNormalizer.normalizeTrailingBindings` and
        // `expr, single_assumption` for `LatexAssumptionsNormalizer`.
        val firstIsRel = LatexSetLogicHelpers.hasRelationOrIn(parts[0]) || parts[0].startsWith("\\begin{cases}")
        if (!firstIsRel) {
            if (parts.drop(1).all { SIMPLE_ASSIGN.matches(it.trim()) }) return false
            val secondIsStrictIneq = parts.size == 2 && LatexSetLogicHelpers.hasRelationOrIn(parts[1]) &&
                !parts[1].contains('=')
            if (secondIsStrictIneq) return false
        }
        return parts.any { LatexSetLogicHelpers.hasRelationOrIn(it) || it.startsWith("\\begin{cases}") }
    }

    /** Entry point called from [LatexPastePreprocessor.preprocess] right after [LatexAlgebraNormalizer.normalizeBeforeCommands]. */
    fun normalize(input: String): String {
        if (!hasTrigger(input)) return input
        var s = LatexOptAndEvalNormalizer.preprocessCosmetics(input)
        // Rewrite intervals early so half-open `[a, b)` / `(a, b]` never unbalance delimiter scanners.
        s = LatexSetLogicHelpers.rewriteIntervals(s)
        s = LatexOptAndEvalNormalizer.rewriteInlineEvalBars(s, ::normalizeClause)
        s = LatexOptAndEvalNormalizer.rewriteProductsAndCondSums(s, ::normalizeClause)
        s = LatexOptAndEvalNormalizer.expandSubstack(s)
        s = LatexSetLogicHelpers.rewriteFloorCeil(s)
        s = LatexSetLogicHelpers.rewriteVectorsAndAngles(s)
        s = LatexSetLogicHelpers.rewriteSetsAndCardinality(s, ::normalizeClause)
        s = LatexOptAndEvalNormalizer.rewriteOptOperators(s, ::normalizeClause)
        s = LatexSetLogicHelpers.rewriteParenTuples(s)
        s = normalizeClause(s)
        return s
    }

    private fun normalizeClause(raw: String): String {
        var s = stripLeadingClauseSep(raw)
        if (s.isEmpty()) return s
        s = normalizeCasesTrailing(s)
        s = normalizeCasesInternals(s)
        s = rewriteTopLevelTuple(s)
        s = rewriteTopLevelCommaClauses(s)
        s = LatexSetLogicHelpers.rewriteIntervals(s)
        s = LatexSetLogicHelpers.rewriteModEquiv(s)
        s = rewriteTrailingQuantifier(s)
        s = rewritePrefixQuantifier(s)
        s = rewriteNegation(s)
        s = LatexSetLogicHelpers.rewriteBinaryInfix(s, ::normalizeClause)
        s = rewriteQuadTrailingRel(s)
        return s
    }

    private fun rewriteTopLevelTuple(input: String): String {
        val s = input.trim()
        val inner = when {
            s.startsWith("\\left(") && s.endsWith("\\right)") &&
                LatexOptAndEvalNormalizer.matchingCloseParen(s, 5) == s.lastIndex ->
                s.substring(6, s.length - 7).trim()
            s.startsWith("(") && s.endsWith(")") &&
                LatexOptAndEvalNormalizer.matchingCloseParen(s, 0) == s.lastIndex ->
                s.substring(1, s.length - 1).trim()
            else -> return s
        }
        val parts = LatexSetLogicHelpers.splitTopLevel(inner, ',')
        if (parts.size < 2 || parts.any { LatexSetLogicHelpers.hasTopLevelRelation(it) }) return s
        return "tuple_expr(${parts.joinToString(", ") { "{${normalizeClause(it)}}" }})"
    }

    private fun rewriteQuadTrailingRel(input: String): String {
        val hit = LatexSetLogicHelpers.findTopLevelCommand(input, listOf("\\quad", "\\qquad")) ?: return input
        val lhs = input.substring(0, hit.first).trim()
        val rhs = input.substring(hit.first + hit.second.length).trim()
        if (lhs.isEmpty() || rhs.isEmpty()) return input
        if (lhs.startsWith("opt_") && LatexSetLogicHelpers.hasRelationOrIn(rhs)) {
            return "eval_where({$lhs}, {${normalizeClause(rhs)}})"
        }
        return input
    }

    private fun normalizeCasesTrailing(input: String): String {
        val s = input.trim()
        if (!s.startsWith("\\begin{cases}")) return s
        val envEnd = LatexSetLogicHelpers.skipCasesEnv(s, 0)
        if (envEnd <= 0 || envEnd >= s.length) return s
        val rest = s.substring(envEnd).trim()
        val cleanedRest = stripLeadingClauseSep(rest)
        if (cleanedRest.isEmpty() || cleanedRest.startsWith("\\begin{cases}") || LatexSetLogicHelpers.hasRelationOrIn(cleanedRest)) {
            return s
        }
        val casesPart = normalizeCasesInternals(s.substring(0, envEnd))
        val targetPart = normalizeClause(cleanedRest)
        return "eval_where({$targetPart}, {$casesPart})"
    }

    private fun normalizeCasesInternals(input: String): String {
        if (!input.contains("\\begin{cases}")) return input
        var s = input
        var pos = 0
        while (pos < s.length) {
            val start = s.indexOf("\\begin{cases}", pos)
            if (start < 0) break
            val end = LatexSetLogicHelpers.skipCasesEnv(s, start)
            if (end <= start) break
            val body = s.substring(start + 13, end - 11)
            val rows = splitCasesRows(body).flatMap { row ->
                expandRowCommasAndIntervals(row).map { normalizeClause(it) }
            }
            val rebuilt = "\\begin{cases} ${rows.joinToString(" \\\\ ")} \\end{cases}"
            s = s.substring(0, start) + rebuilt + s.substring(end)
            pos = start + rebuilt.length
        }
        return s
    }

    private fun expandRowCommasAndIntervals(row: String): List<String> {
        val trimmed = row.trim().trimEnd(',', ';').trim()
        if (trimmed.isEmpty()) return emptyList()
        if (trimmed.contains("\\forall") || trimmed.contains("\\exists") ||
            trimmed.contains("set_builder(") || trimmed.contains("card_set(")
        ) {
            return listOf(trimmed)
        }
        expandMultiVarMembership(trimmed)?.let { return it }
        val parts = LatexSetLogicHelpers.splitTopLevel(trimmed, ',')
        if (parts.size >= 2 && parts.all { LatexSetLogicHelpers.hasRelationOrIn(it) }) {
            return parts.flatMap(::expandSingleIntervalRow)
        }
        return expandSingleIntervalRow(trimmed)
    }

    private fun expandMultiVarMembership(row: String): List<String>? {
        val parts = LatexSetLogicHelpers.splitTopLevel(row, ',')
        if (parts.size < 2) return null
        if (!parts.dropLast(1).all { IDENT_LIST_ITEM.matches(it.trim()) }) return null
        val last = parts.last()
        val hit = LatexSetLogicHelpers.findTopLevelCommand(last, listOf("\\in", "\\notin")) ?: return null
        val lastVar = last.substring(0, hit.first).trim()
        val setPart = last.substring(hit.first + hit.second.length).trim()
        if (!IDENT_LIST_ITEM.matches(lastVar) || setPart.isEmpty()) return null
        val vars = parts.dropLast(1).map { it.trim() } + lastVar
        return vars.flatMap { v -> expandSingleIntervalRow("$v ${hit.second} $setPart") }
    }

    private fun expandSingleIntervalRow(row: String): List<String> {
        val cleaned = stripLeadingClauseSep(row)
        val hdr = Regex("""^([A-Za-zα-ωΑ-Ω](?:_\d+)?)\s*\\in\s*interval_(cc|oo|co|oc)\(""").find(cleaned)
        if (hdr != null && cleaned.endsWith(")")) {
            val v = hdr.groupValues[1].trim()
            val kind = hdr.groupValues[2]
            val inner = cleaned.substring(hdr.range.last + 1, cleaned.length - 1)
            val bounds = LatexSetLogicHelpers.splitTopLevel(inner, ',')
            if (bounds.size == 2) {
                val lo = bounds[0].trim().removePrefix("{").removeSuffix("}").trim()
                val hi = bounds[1].trim().removePrefix("{").removeSuffix("}").trim()
                val loOp = if (kind[0] == 'c') "\\ge" else ">"
                val hiOp = if (kind[1] == 'c') "\\le" else "<"
                val out = mutableListOf<String>()
                if (!lo.contains("\\infty")) out.add("$v $loOp $lo")
                if (!hi.contains("\\infty")) out.add("$v $hiOp $hi")
                return out.ifEmpty { listOf(cleaned) }
            }
        }
        val rawM = Regex(
            """^([A-Za-zα-ωΑ-Ω](?:_\d+)?)\s*\\in\s*(?:\\left)?([(\[])\s*([^,;\]]+?)\s*[,;]\s*([^)\]]+?)\s*(?:\\right)?([)\]])$""",
        ).matchEntire(cleaned) ?: return listOf(cleaned)
        val v = rawM.groupValues[1].trim()
        val loOp = if (rawM.groupValues[2] == "[") "\\ge" else ">"
        val hiOp = if (rawM.groupValues[5] == "]") "\\le" else "<"
        val lo = rawM.groupValues[3].trim()
        val hi = rawM.groupValues[4].trim()
        val out = mutableListOf<String>()
        if (!lo.contains("\\infty")) out.add("$v $loOp $lo")
        if (!hi.contains("\\infty")) out.add("$v $hiOp $hi")
        return out.ifEmpty { listOf(cleaned) }
    }

    private fun rewritePrefixQuantifier(input: String): String {
        val s = input.trim()
        val q = LatexSetLogicHelpers.startsWithQuantifier(s, 0) ?: return s
        val fn = quantifierFn(q)
        val after = stripLeadingClauseSep(s.substring(q.length))
        val split = splitQuantifierBinderAndBody(after) ?: return s
        val binder = normalizeClause(split.first)
        val body = normalizeClause(LatexSetLogicHelpers.unwrapOuterParensIfRel(split.second))
        return "$fn({$binder}, {$body})"
    }

    private fun rewriteTrailingQuantifier(input: String): String {
        val s = input.trim()
        if (LatexSetLogicHelpers.startsWithQuantifier(s, 0) != null) return s
        val hit = LatexSetLogicHelpers.findTopLevelCommand(s, listOf("\\forall", "\\exists", "\\nexists")) ?: return s
        val (idx, _) = hit
        val lhs = s.substring(0, idx).trim().trimEnd(',', ';').trim()
        val rhs = s.substring(idx).trim()
        if (lhs.isEmpty()) return s
        if (lhs.endsWith("\\land") || lhs.endsWith("\\lor") || lhs.endsWith("\\Rightarrow") || lhs.endsWith("\\implies")) {
            return s
        }
        val q = LatexSetLogicHelpers.startsWithQuantifier(rhs, 0) ?: return s
        val afterQ = rhs.substring(q.length).trim()
        if (splitQuantifierBinderAndBody(afterQ) == null) {
            return "${quantifierFn(q)}({${normalizeClause(afterQ)}}, {${normalizeClause(lhs)}})"
        }
        return s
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
        // Pass 1: explicit separators (`\mid`, `\colon`, `:`, `;`, `,`, nested quantifier, `\begin{cases}`).
        splitQuantifierExplicit(s)?.let { return it }
        // Pass 2: `\left(`/`\left[` (even adjacent), whitespace-preceded `(`/body macro after domain set.
        var p = 0
        var b = 0
        var k = 0
        var i = 0
        while (i < s.length) {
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

    private fun splitQuantifierExplicit(s: String): Pair<String, String>? {
        var p = 0
        var b = 0
        var k = 0
        var i = 0
        while (i < s.length) {
            if (p == 0 && b == 0 && k == 0) {
                if (i > 0 && LatexSetLogicHelpers.startsWithQuantifier(s, i) != null) {
                    return s.substring(0, i).trim().trimEnd(',', ';', ':') to s.substring(i).trim()
                }
                if (i > 0 && s.startsWith("\\begin{cases}", i)) {
                    return s.substring(0, i).trim().trimEnd(',', ';', ':') to s.substring(i).trim()
                }
                if (s.startsWith("\\colon", i) && (i + 6 >= s.length || !s[i + 6].isLetter())) {
                    return s.substring(0, i).trim() to s.substring(i + 6).trim()
                }
                if (s.startsWith("\\mid", i) && (i + 4 >= s.length || !s[i + 4].isLetter())) {
                    return s.substring(0, i).trim() to s.substring(i + 4).trim()
                }
                if (s[i] == ':') return s.substring(0, i).trim() to s.substring(i + 1).trim()
                if (s[i] == ';' && i > 0 && s[i - 1] != '\\') {
                    val right = s.substring(i + 1).trim()
                    if (right.isNotEmpty()) return s.substring(0, i).trim() to right
                }
                if (s[i] == ',' && i > 0 && s[i - 1] != '\\') {
                    val left = s.substring(0, i).trim()
                    val right = stripLeadingClauseSep(s.substring(i + 1))
                    val binderOnlyVars = LatexSetLogicHelpers.splitTopLevel(left, ',')
                        .all { IDENT_LIST_ITEM.matches(it.trim()) }
                    val rightContinuesBinder = binderOnlyVars &&
                        Regex("""^[A-Za-zα-ωΑ-Ω](?:_\d+)?(?:\s|\\[,;\s])*(?:,|\\in|\\notin|\\mid|\\colon|:|\\;|\\left\(|\\left\[|\(|\\begin\{)""")
                            .containsMatchIn(right)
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

    private fun looksLikeBody(s: String): Boolean =
        LatexSetLogicHelpers.hasRelationOrIn(s) || s.contains("\\Rightarrow") || s.contains("\\implies") ||
            s.contains("\\iff") || s.contains("\\Leftrightarrow") || s.contains("\\begin{cases}")

    private fun rewriteNegation(input: String): String {
        val s = input.trim()
        if (!s.startsWith("\\neg") || (s.length > 4 && s[4].isLetter())) return s
        val body = s.removePrefix("\\neg").trim()
        return if (body.isNotEmpty()) "not_rel({${normalizeClause(body)}})" else s
    }

    private fun rewriteTopLevelCommaClauses(input: String): String {
        val trimmed = input.trim()
        if (LatexSetLogicHelpers.startsWithQuantifier(trimmed, 0) != null) return input
        if (LatexSetLogicHelpers.findTopLevelCommand(trimmed, listOf("\\colon")) != null) return input
        val parts = LatexSetLogicHelpers.splitTopLevel(trimmed, ',')
        if (parts.size < 2) return input
        // Handle `a, r, d \in set_R(0)` without splitting the variable list into `eval_where`.
        expandMultiVarMembership(input)?.let { expanded ->
            return "\\begin{cases} ${expanded.joinToString(" \\\\ ") { normalizeClause(it) }} \\end{cases}"
        }
        val expandedParts = parts.flatMap { expandSingleIntervalRow(it) }
        val normParts = expandedParts.map { normalizeClause(it) }
        val nonRels = normParts.filter { !isRelationalOrLogicalClause(it) }
        val rels = normParts.filter { isRelationalOrLogicalClause(it) }
        if (nonRels.size == 1 && rels.isNotEmpty()) {
            val cond = if (rels.size == 1) rels[0] else "\\begin{cases} ${rels.joinToString(" \\\\ ")} \\end{cases}"
            return "eval_where({${nonRels[0]}}, {$cond})"
        }
        if (nonRels.size > 1 && rels.isNotEmpty()) {
            val target = "tuple_expr(${nonRels.joinToString(", ") { "{$it}" }})"
            val cond = if (rels.size == 1) rels[0] else "\\begin{cases} ${rels.joinToString(" \\\\ ")} \\end{cases}"
            return "eval_where({$target}, {$cond})"
        }
        if (rels.isEmpty()) {
            return "tuple_expr(${normParts.joinToString(", ") { "{$it}" }})"
        }
        return "\\begin{cases} ${normParts.joinToString(" \\\\ ")} \\end{cases}"
    }

    private fun isRelationalOrLogicalClause(s: String): Boolean =
        LatexSetLogicHelpers.hasTopLevelRelation(s) || s.startsWith("forall_rel(") || s.startsWith("exists_rel(") ||
            s.startsWith("exists_uniq_rel(") || s.startsWith("nexists_rel(") || s.startsWith("not_rel(") ||
            s.startsWith("\\begin{cases}")

    private fun hasTrailingAfterCases(s: String): Boolean {
        val trimmed = s.trim()
        if (!trimmed.startsWith("\\begin{cases}")) return false
        val end = LatexSetLogicHelpers.skipCasesEnv(trimmed, 0)
        if (end !in 1 until trimmed.length) return false
        val rest = stripLeadingClauseSep(trimmed.substring(end).trim())
        return rest.isNotEmpty() && !rest.startsWith("\\begin{cases}") && !LatexSetLogicHelpers.hasRelationOrIn(rest)
    }

    private fun stripLeadingClauseSep(rest: String): String {
        var s = rest.trim()
        while (true) {
            val next = when {
                s.startsWith(",") -> s.substring(1)
                s.startsWith("\\quad") -> s.substring(5)
                s.startsWith("\\qquad") -> s.substring(6)
                s.startsWith("\\ ") -> s.substring(2)
                s.startsWith("\\,") || s.startsWith("\\;") -> s.substring(2)
                else -> break
            }.trim()
            s = next
        }
        return s
    }

    private fun splitCasesRows(body: String): List<String> {
        val out = mutableListOf<String>()
        var depth = 0
        var start = 0
        var i = 0
        while (i < body.length) {
            if (body.startsWith("\\begin{", i)) { depth++; i += 7; continue }
            if (body.startsWith("\\end{", i)) { if (depth > 0) depth--; i += 5; continue }
            if (depth == 0 && body.startsWith("\\\\", i)) {
                out.add(body.substring(start, i).trim())
                start = i + 2
                i += 2
                continue
            }
            i++
        }
        out.add(body.substring(start).trim())
        return out.filter { it.isNotEmpty() }
    }
}
