package org.rustmath.editor.io

/**
 * Binary logic/set/divisibility infix rewriting, relational implication/logic triggers,
 * and `\mid` disambiguation (set-builder filter vs `eval_where` vs `divides`).
 */
internal object LatexLogicInfixHelpers {
    private val QUANT_CMD_LIST = listOf("\\forall", "\\exists", "\\nexists")
    val TOP_LEVEL_LOGIC_CMDS = listOf(
        "\\colon", "\\Leftrightarrow", "\\iff", "\\Rightarrow", "\\implies",
        "\\lor", "\\vee", "\\land", "\\wedge",
    )

    fun hasLatexToken(s: String, token: String): Boolean {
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

    /** True when `\Rightarrow` appears nested or links a relational/logical RHS. */
    fun hasRelationalImplies(s: String): Boolean {
        if (!hasLatexToken(s, "\\Rightarrow")) return false
        val hit = LatexSetLogicHelpers.findTopLevelCommand(s, listOf("\\Rightarrow")) ?: return true
        val rhs = s.substring(hit.first + hit.second.length).trim()
        return rhs.isNotEmpty() && isRelationalOrLogicalRaw(rhs)
    }

    /** True when `\land`/`\lor` appear nested, mixed, or inside `\begin{cases}`. */
    fun hasNestedOrMixedLogic(s: String): Boolean {
        val hasLand = hasLatexToken(s, "\\land")
        val hasLor = hasLatexToken(s, "\\lor")
        if (!hasLand && !hasLor) return false
        if (hasLand && hasLor) return true
        if (s.contains("\\begin{cases}")) return true
        return LatexSetLogicHelpers.findTopLevelCommand(s, listOf("\\land", "\\lor")) == null
    }

    fun isRelationalOrLogicalRaw(raw: String): Boolean {
        val s = unwrapOuterParensIfRel(raw)
        return LatexSetLogicHelpers.hasRelationOrIn(s) ||
            startsWithLogicalHead(s) ||
            TOP_LEVEL_LOGIC_CMDS.any { hasLatexToken(s, it) } ||
            hasLatexToken(s, "\\mid")
    }

    /** True when the leading top-level clause of [raw] is a relation/logical predicate. */
    fun isLeadingRelationalOrLogical(raw: String): Boolean {
        val s = unwrapOuterParensIfRel(raw)
        if (s.isEmpty()) return false
        if (startsWithLogicalHead(s)) return true
        val cutIdx = earliestTopLevelSep(s)
        val head = unwrapOuterParensIfRel(if (cutIdx >= 0) s.substring(0, cutIdx).trim() else s)
        if (head.isEmpty()) return false
        return LatexSetLogicHelpers.hasTopLevelRelation(head) ||
            LatexSetLogicHelpers.findTopLevelCommand(head, listOf("\\mid")) != null ||
            startsWithLogicalHead(head)
    }

    private fun startsWithLogicalHead(s: String): Boolean =
        s.startsWith("\\begin{cases}") ||
            LatexSetLogicHelpers.startsWithQuantifier(s, 0) != null ||
            s.startsWith("\\neg") || s.startsWith("forall_rel(") || s.startsWith("exists_rel(") ||
            s.startsWith("exists_uniq_rel(") || s.startsWith("nexists_rel(") || s.startsWith("not_rel(")

    private fun earliestTopLevelSep(s: String): Int {
        val cmdIdx = LatexSetLogicHelpers.findTopLevelCommand(s, TOP_LEVEL_LOGIC_CMDS)?.first ?: Int.MAX_VALUE
        var commaIdx = Int.MAX_VALUE
        var p = 0
        var b = 0
        var k = 0
        var i = 0
        while (i < s.length && i < cmdIdx) {
            if (s.startsWith("\\begin{", i)) {
                val end = LatexSetLogicHelpers.skipCasesEnv(s, i)
                if (end > i) { i = end; continue }
            }
            when (s[i]) {
                '(' -> p++
                ')' -> if (p > 0) p--
                '{' -> b++
                '}' -> if (b > 0) b--
                '[' -> k++
                ']' -> if (k > 0) k--
                ',' -> if (p == 0 && b == 0 && k == 0 && (i == 0 || s[i - 1] != '\\')) {
                    commaIdx = i
                    break
                }
            }
            i++
        }
        val min = minOf(cmdIdx, commaIdx)
        return if (min == Int.MAX_VALUE) -1 else min
    }

    /** Strips balanced outer `(...)` or `\left(...\right)` unconditionally (for divisibility operands). */
    fun unwrapOuterParens(raw: String): String {
        var s = raw.trim()
        repeat(4) {
            val next = when {
                s.startsWith("\\left(") && s.endsWith("\\right)") &&
                    LatexOptAndEvalNormalizer.matchingCloseParen(s, 5) == s.lastIndex ->
                    s.substring(6, s.length - 7).trim()
                s.startsWith("(") && s.endsWith(")") &&
                    LatexOptAndEvalNormalizer.matchingCloseParen(s, 0) == s.lastIndex ->
                    s.substring(1, s.length - 1).trim()
                else -> return s
            }
            if (next.isEmpty()) return s
            s = next
        }
        return s
    }

    /** Strips balanced outer `(...)` or `\left(...\right)` around a logical/relational formula. */
    fun unwrapOuterParensIfRel(raw: String): String {
        var s = raw.trim()
        repeat(4) {
            val inner = when {
                s.startsWith("\\left(") && s.endsWith("\\right)") &&
                    LatexOptAndEvalNormalizer.matchingCloseParen(s, 5) == s.lastIndex ->
                    s.substring(6, s.length - 7).trim()
                s.startsWith("(") && s.endsWith(")") &&
                    LatexOptAndEvalNormalizer.matchingCloseParen(s, 0) == s.lastIndex ->
                    s.substring(1, s.length - 1).trim()
                else -> return s
            }
            val isRel = LatexSetLogicHelpers.hasRelationOrIn(inner) ||
                inner.contains("\\forall") || inner.contains("\\exists") || inner.contains("\\nexists") ||
                inner.contains("\\Rightarrow") || inner.contains("\\implies") || inner.contains("\\iff") ||
                inner.contains("\\Leftrightarrow") || inner.contains("\\land") || inner.contains("\\lor") ||
                inner.contains("\\wedge") || inner.contains("\\vee")
            if (!isRel) return s
            s = inner
        }
        return s
    }

    /** Rewrites top-level binary logic, set, filter/eval `\mid`, and divisibility operators. */
    fun rewriteBinaryInfix(input: String, recur: (String) -> String): String {
        val s = unwrapOuterParensIfRel(input)
        LatexSetLogicHelpers.findTopLevelCommand(s, listOf("\\colon"))?.let { (idx, cmd) ->
            val lhs = unwrapOuterParensIfRel(s.substring(0, idx).trim())
            val rhs = unwrapOuterParensIfRel(s.substring(idx + cmd.length).trim())
            if (lhs.isNotEmpty() && rhs.isNotEmpty()) return "and_rel({${recur(lhs)}}, {${recur(rhs)}})"
        }
        rewriteFilterOrEvalMid(s, recur)?.let { return it }
        val tiers = listOf(
            listOf("\\Leftrightarrow" to "iff_rel", "\\iff" to "iff_rel"),
            listOf("\\Rightarrow" to "implies_rel", "\\implies" to "implies_rel"),
            listOf("\\lor" to "or_rel", "\\vee" to "or_rel"),
            listOf("\\land" to "and_rel", "\\wedge" to "and_rel"),
            listOf(
                "\\subseteq" to "set_subset", "\\supseteq" to "set_supset",
                "\\subset" to "set_subset", "\\supset" to "set_supset",
                "\\notin" to "set_notin", "\\in" to "set_in",
                "\\gtrless" to "compare_real", "\\nmid" to "not_divides", "\\mid" to "divides",
            ),
            listOf("\\cup" to "set_union", "\\cap" to "set_inter", "\\setminus" to "set_diff"),
        )
        for (tier in tiers) {
            val hit = LatexSetLogicHelpers.findTopLevelCommand(s, tier.map { it.first })
            if (hit != null) {
                val (idx, cmd) = hit
                val fn = tier.first { it.first == cmd }.second
                val rawLhs = s.substring(0, idx).trim()
                val rawRhs = s.substring(idx + cmd.length).trim()
                if (rawLhs.isEmpty() || rawRhs.isEmpty()) continue
                if (cmd == "\\Rightarrow" && !isRelationalOrLogicalRaw(rawRhs)) {
                    return "eval_where({${recur(rawRhs)}}, {${recur(unwrapOuterParensIfRel(rawLhs))}})"
                }
                val isDiv = fn == "divides" || fn == "not_divides"
                val lhs = if (isDiv) unwrapOuterParens(rawLhs) else unwrapOuterParensIfRel(rawLhs)
                val rhs = if (isDiv) unwrapOuterParens(rawRhs) else unwrapOuterParensIfRel(rawRhs)
                return "$fn({${recur(lhs)}}, {${recur(rhs)}})"
            }
        }
        return s
    }

    private fun rewriteFilterOrEvalMid(s: String, recur: (String) -> String): String? {
        val hit = LatexSetLogicHelpers.findTopLevelCommand(s, listOf("\\mid")) ?: return null
        val lhs = s.substring(0, hit.first).trim()
        val rhs = s.substring(hit.first + 4).trim()
        if (lhs.isEmpty() || rhs.isEmpty()) return null
        if (LatexSetLogicHelpers.findTopLevelCommand(lhs, TOP_LEVEL_LOGIC_CMDS) != null ||
            LatexSetLogicHelpers.findTopLevelCommand(lhs, QUANT_CMD_LIST) != null
        ) return null
        if (!isLeadingRelationalOrLogical(rhs)) return null
        val rhsClean = unwrapOuterParensIfRel(rhs)
        return if (LatexSetLogicHelpers.hasRelationOrIn(lhs)) {
            "set_builder({${recur(lhs)}}, {${recur(rhsClean)}})"
        } else {
            "eval_where({${recur(lhs)}}, {${recur(rhsClean)}})"
        }
    }
}
