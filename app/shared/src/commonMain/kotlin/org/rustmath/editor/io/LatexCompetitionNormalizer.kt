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
        "mod_equiv", "divides", "not_divides", "eval_where", "tuple_expr",
        "prod_def", "prod_cond", "sum_cond", "angle_vec", "area_of", "ind_rel", "seq_at",
        "length_of", "ext_count",
    )

    private val TRIGGERS = listOf(
        "\\forall", "\\exists", "\\nexists", "\\#", "\\subseteq", "\\supseteq",
        "\\subset", "\\supset", "\\in", "\\notin", "\\mathbb", "\\varnothing",
        "\\max", "\\min", "\\operatorname*", "\\arg", "\\implies", "\\Leftrightarrow",
        "\\iff", "\\neg", "\\wedge", "\\vee", "\\equiv", "\\pmod", "\\lfloor",
        "\\lceil", "\\prod", "\\substack", "\\vec", "\\angle", "\\gtrless",
        "\\nmid", "\\mid", "\\bigcup", "\\mathbf", "\\middle", "\\limits", "\\iint", "_*",
        "\\operatorname{len}", "\\operatorname{length}", "\\operatorname{Area}",
    )

    private val MIN_MAX_INEQ_TOP = Regex("""^\\(?:min|max)\s*\([\s\S]+\)\s*(?:\\le|\\ge|\\leqslant|\\geqslant|≤|≥|<|>)\s*[\s\S]+$""")
    private val SIMPLE_ASSIGN = Regex("""^[A-Za-z](?:_\d+)?\s*=\s*[^=<>≤≥≠]+$""")
    private val IDENT_LIST_ITEM = Regex("""^[A-Za-zα-ωΑ-Ω](?:_\d+)?$""")

    fun hasTrigger(input: String): Boolean {
        val trimmed = input.trim()
        if (MIN_MAX_INEQ_TOP.matches(trimmed)) return false
        return TRIGGERS.any { LatexLogicInfixHelpers.hasLatexToken(trimmed, it) } ||
            LatexLogicInfixHelpers.hasRelationalImplies(trimmed) ||
            LatexLogicInfixHelpers.hasNestedOrMixedLogic(trimmed) ||
            hasSetBraceTrigger(trimmed) ||
            hasBareSemicolon(trimmed) ||
            hasTrailingAfterCases(trimmed) ||
            hasTopLevelMultiClauseComma(trimmed) ||
            (trimmed.contains("\\left.") && trimmed.contains("\\right|") && !LatexOptAndEvalNormalizer.isPlainEvalBar(trimmed))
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
        var s = LatexQuantifierHelpers.stripLeadingClauseSep(raw)
        if (s.isEmpty()) return s
        s = normalizeCasesTrailing(s)
        s = normalizeCasesInternals(s)
        s = rewriteTopLevelTuple(s)
        s = rewriteTopLevelCommaClauses(s)
        s = LatexSetLogicHelpers.rewriteIntervals(s)
        s = LatexSetLogicHelpers.rewriteModEquiv(s)
        s = LatexQuantifierHelpers.rewriteTrailingQuantifier(s, ::normalizeClause)
        s = LatexQuantifierHelpers.rewritePrefixQuantifier(s, ::normalizeClause)
        s = rewriteNegation(s)
        s = LatexLogicInfixHelpers.rewriteBinaryInfix(s, ::normalizeClause)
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
        val cleanedRest = LatexQuantifierHelpers.stripLeadingClauseSep(rest)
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
        if (trimmed.contains("\\forall") || trimmed.contains("\\exists") || trimmed.contains("\\nexists") ||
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
            .map(LatexQuantifierHelpers::stripLeadingClauseSep)
        if (parts.size < 2) return null
        if (!parts.dropLast(1).all { IDENT_LIST_ITEM.matches(it) }) return null
        val last = parts.last()
        val hit = LatexSetLogicHelpers.findTopLevelCommand(last, listOf("\\in", "\\notin")) ?: return null
        val lastVar = LatexQuantifierHelpers.stripLeadingClauseSep(last.substring(0, hit.first))
        val setPart = last.substring(hit.first + hit.second.length).trim()
        if (!IDENT_LIST_ITEM.matches(lastVar) || setPart.isEmpty()) return null
        val vars = parts.dropLast(1) + lastVar
        return vars.flatMap { v -> expandSingleIntervalRow("$v ${hit.second} $setPart") }
    }

    private fun expandSingleIntervalRow(row: String): List<String> {
        val cleaned = LatexQuantifierHelpers.stripLeadingClauseSep(row)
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

    private fun rewriteNegation(input: String): String {
        val s = input.trim()
        if (!s.startsWith("\\neg") || (s.length > 4 && s[4].isLetter())) return s
        val body = s.removePrefix("\\neg").trim()
        return if (body.isNotEmpty()) "not_rel({${normalizeClause(body)}})" else s
    }

    private fun rewriteTopLevelCommaClauses(input: String): String {
        val trimmed = input.trim()
        if (LatexSetLogicHelpers.startsWithQuantifier(trimmed, 0) != null) return input
        if (shouldDeferCommaToInfix(trimmed)) return input
        val parts = splitCommaClausesOutsideQuantifiers(trimmed)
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

    /** Keep top-level logic connectives / filter `\mid` intact before splitting commas. */
    private fun shouldDeferCommaToInfix(trimmed: String): Boolean {
        val logicHit = LatexSetLogicHelpers.findTopLevelCommand(
            trimmed,
            LatexLogicInfixHelpers.TOP_LEVEL_LOGIC_CMDS,
        )
        if (logicHit != null) {
            val before = trimmed.substring(0, logicHit.first).trim()
            val beforeParts = LatexSetLogicHelpers.splitTopLevel(before, ',')
            if (beforeParts.size <= 1 || LatexLogicInfixHelpers.isRelationalOrLogicalRaw(beforeParts[0])) {
                return true
            }
        }
        val midHit = LatexSetLogicHelpers.findTopLevelCommand(trimmed, listOf("\\mid"))
        if (midHit != null) {
            val before = trimmed.substring(0, midHit.first).trim()
            val after = trimmed.substring(midHit.first + 4).trim()
            if (LatexSetLogicHelpers.splitTopLevel(before, ',').size <= 1 &&
                LatexLogicInfixHelpers.isLeadingRelationalOrLogical(after)
            ) {
                return true
            }
        }
        return false
    }

    /** Splits top-level commas while stopping once a top-level quantifier starts. */
    private fun splitCommaClausesOutsideQuantifiers(input: String): List<String> {
        val out = mutableListOf<String>()
        var p = 0
        var b = 0
        var k = 0
        var start = 0
        var i = 0
        while (i < input.length) {
            if (input.startsWith("\\begin{", i)) {
                val end = LatexSetLogicHelpers.skipCasesEnv(input, i)
                if (end > i) { i = end; continue }
            }
            if (p == 0 && b == 0 && k == 0 && LatexSetLogicHelpers.startsWithQuantifier(input, i) != null) {
                break
            }
            when (input[i]) {
                '(' -> p++
                ')' -> if (p > 0) p--
                '{' -> b++
                '}' -> if (b > 0) b--
                '[' -> k++
                ']' -> if (k > 0) k--
                ',' -> if (p == 0 && b == 0 && k == 0 && (i == 0 || input[i - 1] != '\\')) {
                    out.add(input.substring(start, i).trim())
                    start = i + 1
                }
            }
            i++
        }
        out.add(input.substring(start).trim())
        return out.filter { it.isNotEmpty() }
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
        val rest = LatexQuantifierHelpers.stripLeadingClauseSep(trimmed.substring(end).trim())
        return rest.isNotEmpty() && !rest.startsWith("\\begin{cases}") && !LatexSetLogicHelpers.hasRelationOrIn(rest)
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
