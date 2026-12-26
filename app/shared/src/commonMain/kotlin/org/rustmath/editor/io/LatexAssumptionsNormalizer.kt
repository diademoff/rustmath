package org.rustmath.editor.io

/**
 * Normalizes textbook trailing assumptions (`expr, a >= 0, b <= 0`, `system(...), a != 0`),
 * exact number comparisons (`A \mathrel{?} B`, `A \text{ или } B`), and conditional
 * evaluation statements (`eq1, eq2 \Rightarrow expr`, `expr \text{ if } eq`) into
 * canonical `system(...)` or `compare(...)` calls before AST parsing.
 */
internal object LatexAssumptionsNormalizer {
    private val COMPARE_SEP = Regex("""\s*(?:\\mathrel\s*\{\s*\?\s*}|\\text\s*\{\s*или\s*}|\s+или\s+)\s*""")
    private val UNION_ARRAY_FULL = Regex("""^\\left\[\s*\\begin\{array}\{[^}]*}([\s\S]+?)\\end\{array}\s*(?:\\right\.?)?$""")
    private val UNION_ARRAY_INLINE = Regex("""\\left\[\s*\\begin\{array}\{[^}]*}([\s\S]+?)\\end\{array}\s*(?:\\right\.?)?""")
    private val MIN_MAX_INEQ = Regex("""^\\(min|max)\s*\(([\s\S]+)\)\s*(\\le|\\ge|\\leqslant|\\geqslant|≤|≥|<|>)\s*([\s\S]+)$""")
    private val CASES_TRAILING_COND = Regex("""^([\s\S]+?),\s*(?:\\quad|\\qquad|\\,|\\;|\s)*([A-Za-zα-ωΑ-Ω](?:_\d+)?\s*(?:\\le|\\ge|\\leqslant|\\geqslant|\\ne|≤|≥|≠|<|>)\s*[^,]+)$""")
    private val TRAILING_PAREN_ASSUMP = Regex("""^([\s\S]+?)(?:\\quad|\\qquad|\\,|\\;|\s+)\(\s*([^()]+)\s*\)$""")
    private val IF_COND_SEP = Regex("""^([\s\S]+?)\s*\\text\s*\{\s*(?:if|при|если)\s*}\s*([\s\S]+)$""")
    private val IMPLIES_SEP = Regex("""^([\s\S]+?)\s*\\Rightarrow\s*([\s\S]+)$""")
    private val LAND_SEP = Regex("""\s*\\land\s*""")
    private val LOR_SEP = Regex("""\s*\\lor\s*""")
    private val INTERVAL_MEM = Regex("""^([A-Za-zα-ωΑ-Ω](?:_\d+)?)\s*\\in\s*([(\[])\s*([^,\]]+)\s*,\s*([^)\]]+)\s*([)\]])$""")
    private val REL_OPS = listOf("≤", "≥", "≠", "<", ">")
    private val EQ_OR_REL = listOf("≤", "≥", "≠", "<", ">", "=")

    private fun renderUnionRows(body: String): String? {
        val rows = body
            .split("\\\\")
            .map { it.replace("&", " ").trim().trimEnd(',', ';').trim() }
            .filter { it.isNotEmpty() }
        if (rows.size < 2) return null
        val rendered = rows.map { row ->
            val parts = expandLatexChainedIneq(row)
            if (parts.size == 2) "system({${parts[0]}}, {${parts[1]}})" else "{$row}"
        }
        return "union_ineq(${rendered.joinToString(", ")})"
    }

    private fun expandChainedInCases(input: String): String {
        val prefix = "\\begin{cases}"
        val suffix = "\\end{cases}"
        if (!input.startsWith(prefix) || !input.endsWith(suffix)) return input
        val body = input.substring(prefix.length, input.length - suffix.length)
        val rows = body.split("\\\\").flatMap(LatexSetLogicHelpers::splitRelationRowCommas).filter { it.isNotEmpty() }
        if (rows.size == 1 && rows[0].startsWith("union_ineq(")) return rows[0]
        val expanded = rows.flatMap { row ->
            if (row.startsWith("union_ineq(")) {
                listOf(row)
            } else {
                val tc = CASES_TRAILING_COND.matchEntire(row)
                val baseRows = if (tc != null) listOf(tc.groupValues[1].trim(), tc.groupValues[2].trim()) else listOf(row)
                baseRows.flatMap(::expandLatexChainedIneq)
            }
        }
        return if (expanded == rows) input else "$prefix ${expanded.joinToString(" \\\\ ")} $suffix"
    }

    private fun normalizeMinMaxIneq(s: String): String? {
        val m = MIN_MAX_INEQ.matchEntire(s) ?: return null
        val kind = m.groupValues[1]
        val args = splitTopLevelCommas(m.groupValues[2])
        val op = m.groupValues[3]
        val rhs = m.groupValues[4].trim()
        if (args.size != 2 || rhs.isEmpty()) return null
        val isGe = op == "\\ge" || op == "\\geqslant" || op == "≥" || op == ">"
        val isAnd = (kind == "min" && isGe) || (kind == "max" && !isGe)
        val r1 = "${args[0]} $op $rhs"
        val r2 = "${args[1]} $op $rhs"
        return if (isAnd) "\\begin{cases} $r1 \\\\ $r2 \\end{cases}" else "union_ineq({$r1}, {$r2})"
    }

    private val LATEX_INEQ_OPS = listOf("\\le", "\\ge", "\\leqslant", "\\geqslant", "≤", "≥", "<", ">")
    private val LOGICAL_CONNECTIVES = listOf(
        "\\Rightarrow", "\\implies", "\\Leftrightarrow", "\\iff", "\\land", "\\lor", "\\wedge", "\\vee",
    )

    private fun expandLatexChainedIneq(row: String): List<String> {
        if (LatexSetLogicHelpers.findTopLevelCommand(row, LOGICAL_CONNECTIVES) != null) return listOf(row)
        val hits = mutableListOf<Pair<Int, String>>()
        var p = 0
        var b = 0
        var i = 0
        while (i < row.length) {
            when (row[i]) {
                '(' -> p++
                ')' -> if (p > 0) p--
                '{' -> b++
                '}' -> if (b > 0) b--
                else -> if (p == 0 && b == 0) {
                    val m = LATEX_INEQ_OPS.firstOrNull { op ->
                        row.startsWith(op, i) &&
                            (!op.startsWith("\\") || i + op.length >= row.length || !row[i + op.length].isLetter())
                    }
                    if (m != null) {
                        hits.add(i to m)
                        i += m.length
                        continue
                    }
                }
            }
            i++
        }
        if (hits.size != 2) return listOf(row)
        val (i1, op1) = hits[0]
        val (i2, op2) = hits[1]
        val a = row.substring(0, i1).trim()
        val mid = row.substring(i1 + op1.length, i2).trim()
        val c = row.substring(i2 + op2.length).trim()
        return if (a.isNotEmpty() && mid.isNotEmpty() && c.isNotEmpty()) {
            listOf("$a $op1 $mid", "$mid $op2 $c")
        } else listOf(row)
    }

    /** Handles `\mathrel{?}`, `\text{ или }`, `\text{ if }`, `\Rightarrow` before command stripping. */
    fun normalizeBeforeCommands(input: String): String {
        val s = input.trim()
        if (s.isEmpty()) return s
        val ua = UNION_ARRAY_FULL.matchEntire(s)
        if (ua != null) {
            renderUnionRows(ua.groupValues[1])?.let { return it }
        }
        normalizeMinMaxIneq(s)?.let { return it }
        val hasImplication = s.contains("\\Rightarrow") || s.contains("\\implies") ||
            s.contains("\\iff") || s.contains("\\Leftrightarrow")
        if (LAND_SEP.containsMatchIn(s) && !s.contains("\\begin{") && !s.contains("\\lor") && !hasImplication) {
            val parts = LAND_SEP.split(s).map { it.trim() }.filter { it.isNotEmpty() }
            if (parts.size >= 2) return "\\begin{cases} ${parts.joinToString(" \\\\ ")} \\end{cases}"
        }
        if (LOR_SEP.containsMatchIn(s) && !s.contains("\\begin{") && !s.contains("\\land") && !hasImplication) {
            val parts = LOR_SEP.split(s).map { it.trim() }.filter { it.isNotEmpty() }
            if (parts.size >= 2) return "union_ineq(${parts.joinToString(", ") { "{$it}" }})"
        }
        if (UNION_ARRAY_INLINE.containsMatchIn(s) && s.contains("\\begin{cases}")) {
            val replaced = UNION_ARRAY_INLINE.replace(s) { m -> renderUnionRows(m.groupValues[1]) ?: m.value }
            if (replaced != s) return expandChainedInCases(replaced)
        }
        if (s.startsWith("\\begin{cases}") && s.endsWith("\\end{cases}")) {
            val expanded = expandChainedInCases(s)
            if (expanded != s) return expanded
        }
        val tp = TRAILING_PAREN_ASSUMP.matchEntire(s)
        if (tp != null && !s.contains("\\begin{")) {
            val head = tp.groupValues[1].trim()
            val condRaw = tp.groupValues[2].trim()
            if (head.isNotEmpty() && (condRaw.contains("\\le") || condRaw.contains("\\ge") || condRaw.contains("\\ne") || condRaw.contains('<') || condRaw.contains('>'))) {
                return "$head, $condRaw"
            }
        }
        if (COMPARE_SEP.containsMatchIn(s) && !s.contains("\\begin{")) {
            val parts = COMPARE_SEP.split(s).map { it.trim() }.filter { it.isNotEmpty() }
            if (parts.size == 2) {
                return "compare_real({${parts[0]}}, {${parts[1]}})"
            }
        }
        val imp = IMPLIES_SEP.matchEntire(s)
        if (imp != null && !s.contains("\\begin{")) {
            val givens = splitTopLevelCommas(imp.groupValues[1])
            val target = imp.groupValues[2].trim()
            if (givens.isNotEmpty() && target.isNotEmpty() && givens.all { it.contains('=') } &&
                !LatexSetLogicHelpers.hasRelationOrIn(target)
            ) {
                val all = listOf(target) + givens
                return "system(${all.joinToString(", ") { "{$it}" }})"
            }
        }
        val ifm = IF_COND_SEP.matchEntire(s)
        if (ifm != null && !s.contains("\\begin{")) {
            val lhs = ifm.groupValues[1].trim()
            val rhs = ifm.groupValues[2].trim()
            val conds = splitTopLevelCommas(rhs)
            if (lhs.isNotEmpty() && conds.isNotEmpty() && !lhs.contains(',')) {
                val expanded = conds.flatMap(::expandConstraint)
                val all = listOf(lhs) + expanded
                return "system(${all.joinToString(", ") { "{$it}" }})"
            }
        }
        return s
    }

    /** Wraps trailing domain/parameter constraints (`expr, a ≥ 0`, `system(...), a ≠ 0`) into `system(...)`. */
    fun normalizeTrailingAssumptions(input: String): String {
        val s = input.trim()
        if (!s.contains(',')) return s
        val parts = splitTopLevelCommas(s)
        if (parts.size < 2) return s
        if (parts.size == 2 &&
            EQ_OR_REL.none { parts[0].contains(it) || parts[1].contains(it) } &&
            extractSymbols(parts[0]).isEmpty() && extractSymbols(parts[1]).isEmpty() &&
            (parts[0].contains("sqrt") || parts[1].contains("sqrt") || parts[0].contains("root") || parts[1].contains("root"))
        ) {
            return "compare_real({${parts[0]}}, {${parts[1]}})"
        }
        val head = parts.first()
        val tail = parts.drop(1)
        if (tail.any { !isConstraintClause(it) }) return s
        val conds = tail.flatMap(::expandConstraint)
        if (conds.isEmpty()) return s
        val headSyms = extractSymbols(head)
        val condSyms = conds.flatMap(::extractSymbols).toSet()
        if (condSyms.isEmpty() || !headSyms.containsAll(condSyms)) return s
        if (REL_OPS.any { head.contains(it) } && !head.startsWith("system(") && condSyms.size >= headSyms.size) {
            return s
        }
        if (head.startsWith("system(") && head.endsWith(")")) {
            val inner = head.substring(7, head.length - 1).trim()
            val suffix = conds.joinToString(", ") { "{$it}" }
            return "system($inner, $suffix)"
        }
        val all = listOf(head) + conds
        return "system(${all.joinToString(", ") { "{$it}" }})"
    }

    private fun isConstraintClause(clause: String): Boolean {
        val c = clause.trim()
        if (c.isEmpty() || c.contains("\\text{")) return false
        if (INTERVAL_MEM.matches(c)) return true
        // Must contain a relation operator (`<`, `>`, `≤`, `≥`, `≠`) and not `=` alone (except when inside `≤`/`≥`/`≠`)
        if (REL_OPS.any { c.contains(it) }) return true
        return false
    }

    private fun expandConstraint(clause: String): List<String> {
        val c = clause.trim()
        val im = INTERVAL_MEM.matchEntire(c)
        if (im != null) {
            val v = im.groupValues[1]
            val loOp = if (im.groupValues[2] == "[") "≥" else ">"
            val hiOp = if (im.groupValues[5] == "]") "≤" else "<"
            return listOf("$v $loOp ${im.groupValues[3].trim()}", "$v $hiOp ${im.groupValues[4].trim()}")
        }
        // Split chained inequalities `A < B ≤ C` into `A < B` and `B ≤ C`.
        if (LatexSetLogicHelpers.findTopLevelCommand(c, LOGICAL_CONNECTIVES) != null) return listOf(c)
        val tokens = findTopLevelRelations(c)
        if (tokens.size == 2) {
            val (i1, op1) = tokens[0]
            val (i2, op2) = tokens[1]
            val a = c.substring(0, i1).trim()
            val b = c.substring(i1 + op1.length, i2).trim()
            val d = c.substring(i2 + op2.length).trim()
            if (a.isNotEmpty() && b.isNotEmpty() && d.isNotEmpty()) {
                return listOf("$a $op1 $b", "$b $op2 $d")
            }
        }
        return listOf(c)
    }

    private fun findTopLevelRelations(s: String): List<Pair<Int, String>> {
        val out = mutableListOf<Pair<Int, String>>()
        var p = 0
        var b = 0
        var k = 0
        var i = 0
        while (i < s.length) {
            when (s[i]) {
                '(' -> p++
                ')' -> if (p > 0) p--
                '{' -> b++
                '}' -> if (b > 0) b--
                '[' -> k++
                ']' -> if (k > 0) k--
                else -> if (p == 0 && b == 0 && k == 0) {
                    val matched = EQ_OR_REL.firstOrNull { s.startsWith(it, i) }
                    if (matched != null) {
                        out.add(i to matched)
                        i += matched.length
                        continue
                    }
                }
            }
            i++
        }
        return out
    }

    private fun splitTopLevelCommas(input: String): List<String> {
        val out = mutableListOf<String>()
        var parens = 0
        var braces = 0
        var brackets = 0
        var start = 0
        for (i in input.indices) {
            when (input[i]) {
                '(' -> parens++
                ')' -> if (parens > 0) parens--
                '{' -> braces++
                '}' -> if (braces > 0) braces--
                '[' -> brackets++
                ']' -> if (brackets > 0) brackets--
                ',' -> if (parens == 0 && braces == 0 && brackets == 0) {
                    out.add(input.substring(start, i).trim())
                    start = i + 1
                }
            }
        }
        out.add(input.substring(start).trim())
        return out.filter { it.isNotEmpty() }
    }

    private fun extractSymbols(text: String): Set<String> {
        val cleaned = Regex("""\\(?:[a-zA-Z]+)|(?:sin|cos|tan|cot|sec|csc|ln|log10|log|exp|sqrt|root|abs|system|mat|mat_row|frac|mfrac|pi)\b""")
            .replace(text, " ")
        return Regex("""[A-Za-zα-ωΑ-Ω](?:_\d+)?""")
            .findAll(cleaned)
            .map { it.value }
            .filter { it != "e" && it != "i" && it != "d" }
            .toSet()
    }
}
