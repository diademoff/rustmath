package org.rustmath.editor.io

import org.rustmath.ui.i18n.EditorText

/** Resolve paired delimiters before the ordinary absolute-value and operator scans. */
internal object LatexBoundaries {
    private val pointDeriv = Regex(
        """^(?:\\left\.\s*)?\\frac\s*\{d(?:\s*\^\s*(?:\{(\d+)}|(\d+)))?}\s*\{d([a-zA-Z])(?:\s*\^\s*(?:\{\d+}|\d+))?}\s*(?:\\left)?\(([\s\S]+?)(?:\\right)?\)\s*(?:\\right)?\\?\|\s*_\s*\{\s*([a-zA-Z])\s*=\s*([^{}]+(?:\{[^{}]*}[^{}]*)*)\s*}$""",
    )
    private val evalBinding = Regex("""^([a-zA-Z](?:_\d+)?)\s*=\s*([\s\S]+)$""")
    private val evalBarMarker = Regex("""(?:\\right\s*)?\\?\|\s*_\s*\{""")
    private val namedBar = Regex("""(?:\\(?:left|right)\s*)?\\([lr])vert\b""")
    private val prime = Regex("""\\(sin|cos|tan|cot|sec|csc)\s*\^\s*(\d+|\{\d+})\s+([a-zA-Z])\s+([a-zA-Z]['′])""")
    private val declared = Regex("""\\i\b""")
    private val joined = Regex("""(?<![\\\w])iz(?=_\d+\b)""")
    private val spaced = Regex("""\\i\s+(?=z_\d+\b)""")

    fun ambiguous(input: String) = input.contains("\\begin{cases}") &&
        joined.containsMatchIn(input) && !declared.containsMatchIn(input)

    private val denominator = Regex(
        """[/÷]\s*[+−-]?\s*(\d+(?:\.\d+)?|\([^()]*\)|\p{L}+(?:_\d+)?)(?:\^\d+)?\s*""",
    )
    private val ambiguousLatexDiv = Regex("""\\div\b\s*[+−-]?\s*\d+(?:\.\d+)?\s*\(""")

    private val implicitFactor = Regex("""[\p{L}\d(]|\\(?:pi|sqrt|i|e)\b""")
    private fun ambiguousDivision(input: String) = ambiguousLatexDiv.containsMatchIn(input) ||
        denominator.findAll(input).any {
            val atom = it.groupValues[1]
            if (atom in AstCallBuilders.KNOWN_FUNCS) return@any false
            val joined = atom.length > 1 && atom.all(Char::isLetter) && atom != "pi" &&
                !(atom.length == 2 && atom.startsWith('d'))
            joined || implicitFactor.matchesAt(input, it.range.last + 1)
        }

    private fun unbalanced(input: String): Boolean {
        var depth = 0
        for (c in input) {
            if (c == '(') depth++
            if (c == ')' && --depth < 0) return true
        }
        return depth != 0
    }

    fun unwrapProtocol(text: String): String {
        var s = text
        var wrappers = 0
        while (s.startsWith('{') && s.endsWith('}')) {
            if (++wrappers > 64) throw PasteLimitExceeded()
            var depth = 0
            for ((i, c) in s.withIndex()) {
                if (c == '{') depth++
                if (c == '}' && --depth == 0 && i < s.lastIndex) return s
            }
            if (depth != 0) break
            s = s.substring(1, s.lastIndex).trim()
        }
        return s
    }

    fun pasteHint(input: String): EditorText? {
        val checked = LatexSetLogicHelpers.rewriteIntervals(input.replace("\\middle|", "\\mid"))
        return when {
            input.length > 65_536 -> EditorText.TOO_LONG
            unbalanced(checked) -> EditorText.PARENTHESES
            ambiguous(input) -> EditorText.IMAGINARY
            ambiguousDivision(input) -> EditorText.DENOMINATOR
            checked.count { it == '|' } % 2 != 0 && !checked.contains(Regex("""\|\s*_\s*\{""")) ->
                EditorText.CLOSE_ABS
            else -> null
        }
    }

    fun normalize(input: String): String {
        var depth = 0
        var unmatched = false
        var s = namedBar.replace(input) {
            if (it.groupValues[1] == "l") {
                depth++
                "\\left|"
            } else {
                if (--depth < 0) unmatched = true
                "\\right|"
            }
        }
        if (depth != 0 || unmatched) return ""
        if (s.contains("\\left.") || Regex("""\\?\|\s*_\s*\{""").containsMatchIn(s)) {
            val trimmed = s.trim()
            val md = pointDeriv.matchEntire(trimmed)
            if (md != null) {
                val ord = md.groupValues[1].ifEmpty { md.groupValues[2] }.toIntOrNull() ?: 1
                val x = md.groupValues[3]
                val body = md.groupValues[4].trim()
                val v = md.groupValues[5]
                val value = md.groupValues[6].trim()
                if (x != v || ord !in 1..6 || Regex("""\b[fgh]\s*\(""").containsMatchIn(body) || unbalanced(body)) {
                    return ""
                }
                val diffCall = if (ord == 1) {
                    "derivation_diff($x, {$body})"
                } else {
                    "nderivation_diff($x, $ord, {$body})"
                }
                s = "eval_at($diffCall, $v, {$value})"
            } else {
                if (Regex("""^(?:\\left\.\s*)?\\frac\s*\{d""").containsMatchIn(trimmed)) return ""
                s = parseMultiPointExpr(trimmed) ?: return ""
            }
        }
        if (s.count { it == '|' } % 2 != 0) return ""
        if (s.contains("\\begin{cases}") && declared.containsMatchIn(s)) {
            s = joined.replace(s) { "\\i*z" }
            s = Regex("""(?<![\\\w])i(?!\w)""").replace(s) { "\\i" }
        }
        s = spaced.replace(s) { "\\i*" }
        return prime.replace(s) { m ->
            val (f, power, arg, derivative) = m.destructured
            "$f($arg)^$power*$derivative"
        }
    }

    private fun parseMultiPointExpr(trimmed: String): String? {
        val bar = evalBarMarker.findAll(trimmed).lastOrNull() ?: return null
        val braceOpen = bar.range.last
        var depth = 0
        var braceClose = -1
        for (i in braceOpen until trimmed.length) {
            when (trimmed[i]) {
                '{' -> depth++
                '}' -> if (--depth == 0) {
                    braceClose = i
                    break
                }
            }
        }
        if (braceClose != trimmed.lastIndex) return null
        var body = trimmed.substring(0, bar.range.first).trim()
        if (body.startsWith("\\left.")) body = body.removePrefix("\\left.").trim()
        if (body.isEmpty() || Regex("""\b[fgh]\s*\(""").containsMatchIn(body) || unbalanced(body)) {
            return null
        }
        val sub = trimmed.substring(braceOpen + 1, braceClose).trim()
        val clauses = LatexAlgebraNormalizer.splitTopLevelCommas(sub)
        if (clauses.isEmpty()) return null
        val pairs = clauses.map { clause ->
            val m = evalBinding.matchEntire(clause) ?: return null
            val v = m.groupValues[1].trim()
            val value = m.groupValues[2].trim()
            if (value.isEmpty() || value.contains('=')) return null
            "$v, {$value}"
        }
        return "eval_at({$body}, ${pairs.joinToString(", ")})"
    }
}
