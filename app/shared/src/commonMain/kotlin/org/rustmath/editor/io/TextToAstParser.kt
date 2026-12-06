package org.rustmath.editor.io

import org.rustmath.editor.model.LimitDirection
import org.rustmath.editor.model.MathNode
import org.rustmath.editor.model.RowNode
import org.rustmath.editor.model.TokenKind

/**
 * Lightweight, panic-free parser turning plain infix math, protocol strings, or basic LaTeX
 * into a 2D [RowNode] tree.
 *
 * Powers both:
 * 1. Smart clipboard paste into the structural editor (`(a+b)/c`, `\frac{a}{b}`, `\sqrt[3]{x}`).
 * 2. Rich 2D formula rendering for `math-ffi` outputs (`problem`, `before`, `after`, `answer`).
 */
object TextToAstParser {
    private val KNOWN_FUNCS = setOf(
        "sqrt", "root2", "root", "abs", "ln", "log10", "log", "exp",
        "sin", "cos", "tan", "cot", "sec", "csc",
        "asin", "acos", "atan", "acot", "asec", "acsc",
        "sinh", "cosh", "tanh", "coth", "sech", "csch",
        "asinh", "acosh", "atanh", "acoth", "asech", "acsch",
        "frac", "system", "lim", "lim_left", "lim_right",
        "integral", "integral_def",
        "derivation_diff", "nderivation_diff", "derivation_prime", "derivation2_prime",
        "sigma_def", "mat", "mat_row", "det",
        "factorial", "choose", "permutation", "deg",
        "real", "imag", "conj", "function", "eval_expr", "evaluate_expr",
    )

    fun parse(input: String): RowNode {
        val trimmed = input.trim()
        if (trimmed.isEmpty()) return RowNode()
        val isProtocol = trimmed.length >= 2 &&
            trimmed.startsWith('{') &&
            trimmed.endsWith('}') &&
            matchingClose(trimmed, 0, '{', '}') == trimmed.lastIndex
        val unwrapped = stripOuterBraces(trimmed)
        return Parser(unwrapped, preserveInlineDivision = isProtocol).parseRow(stopChars = emptySet())
    }

    /**
     * Parses canonical solver output (`before`, `after`, `answer`) into a clean 2D [RowNode],
     * prettifying canonical artifacts such as `x + -3` -> `x − 3`.
     */
    fun parseForDisplay(input: String): RowNode = prettifyRow(parse(input))

    private fun prettifyRow(row: RowNode): RowNode {
        val cleaned = mutableListOf<MathNode>()
        var i = 0
        while (i < row.children.size) {
            val cur = prettifyNode(row.children[i])
            val next = row.children.getOrNull(i + 1)
            // Collapse `+ −` into a single subtraction operator `−`
            if (cur is MathNode.Token && cur.kind == TokenKind.OPERATOR && cur.text == "+" &&
                next is MathNode.Token && next.kind == TokenKind.OPERATOR && next.text == "−"
            ) {
                cleaned.add(MathNode.Token(TokenKind.OPERATOR, "−"))
                i += 2
                continue
            }
            cleaned.add(cur)
            i++
        }
        return RowNode(cleaned)
    }

    private fun prettifyNode(node: MathNode): MathNode {
        if (node.slotCount == 0) return node
        var current = node
        for (s in 0 until node.slotCount) {
            current = current.withSlot(s, prettifyRow(current.slotAt(s)))
        }
        return current
    }

    private fun stripOuterBraces(text: String): String {
        var s = text
        while (s.length >= 2 && s.startsWith('{') && s.endsWith('}') && matchingClose(s, 0, '{', '}') == s.lastIndex) {
            s = s.substring(1, s.lastIndex).trim()
        }
        return s
    }

    private fun matchingClose(text: String, openIdx: Int, open: Char, close: Char): Int {
        var depth = 0
        for (i in openIdx until text.length) {
            when (text[i]) {
                open -> depth++
                close -> {
                    depth--
                    if (depth == 0) return i
                }
            }
        }
        return -1
    }

    private class Parser(
        private val src: String,
        private val preserveInlineDivision: Boolean = false,
    ) {
        private var pos = 0

        fun parseRow(stopChars: Set<Char>): RowNode {
            val raw = mutableListOf<MathNode>()
            while (pos < src.length) {
                val hadSpaces = skipSpaces()
                if (pos >= src.length || src[pos] in stopChars) break

                val ch = src[pos]
                // Preserve numeric boundary across whitespace (`2 2^3` -> `2·2^3`, never `22^3`).
                if (hadSpaces && ch.isDigit() && raw.lastOrNull().let { it is MathNode.Token && (it.kind == TokenKind.DIGIT || it.kind == TokenKind.DECIMAL) }) {
                    raw.add(MathNode.Token(TokenKind.OPERATOR, "·"))
                }
                when {
                    ch == '\\' -> raw.addAll(parseBackslashCommand())
                    ch.isDigit() -> raw.addAll(parseNumberTokens())
                    ch == '.' -> {
                        pos++
                        raw.add(MathNode.Token(TokenKind.DECIMAL, "."))
                    }

                    ch == '(' -> {
                        pos++
                        val inner = parseRow(setOf(')'))
                        if (pos < src.length && src[pos] == ')') pos++
                        raw.add(MathNode.Parens(inner))
                    }

                    ch == '{' -> {
                        pos++
                        val inner = parseRow(setOf('}'))
                        if (pos < src.length && src[pos] == '}') pos++
                        raw.addAll(inner.children)
                    }

                    ch == '^' -> {
                        pos++
                        val base = popPowerBase(raw)
                        val exp = parsePrimaryAsRow()
                        raw.add(MathNode.Power(base, exp))
                    }

                    ch == '/' -> {
                        pos++
                        if (preserveInlineDivision) {
                            // Inside wire protocol `{...}`, visual fractions use `frac(...)` while `/` is inline `÷`.
                            raw.add(MathNode.Token(TokenKind.OPERATOR, "÷"))
                        } else {
                            val num = popFractionNumerator(raw)
                            val den = parseFractionDenominator()
                            raw.add(MathNode.Fraction(num, den))
                        }
                    }

                    ch == '<' || ch == '>' || ch == '!' || ch == '=' -> raw.add(parseRelation())
                    ch == '≤' || ch == '≥' || ch == '≠' -> {
                        pos++
                        raw.add(MathNode.Token(TokenKind.RELATION, ch.toString()))
                    }

                    ch == '+' || ch == '-' || ch == '−' || ch == '*' || ch == '×' || ch == '·' || ch == '÷' -> {
                        pos++
                        val display = when (ch) {
                            '*' -> "·"
                            '-' -> "−"
                            else -> ch.toString()
                        }
                        raw.add(MathNode.Token(TokenKind.OPERATOR, display))
                    }

                    ch == '\'' || ch == '′' -> {
                        pos++
                        raw.add(MathNode.Token(TokenKind.OPERATOR, "′"))
                    }

                    ch == ',' -> {
                        pos++
                        raw.add(MathNode.Token(TokenKind.COMMA, ","))
                    }

                    ch == 'π' || ch == '∞' -> {
                        pos++
                        raw.add(MathNode.Token(TokenKind.CONSTANT, ch.toString()))
                    }

                    ch == '√' -> {
                        pos++
                        raw.add(MathNode.Sqrt(parsePrimaryAsRow()))
                    }

                    ch.isLetter() -> raw.addAll(parseIdentifierOrCall())
                    else -> {
                        pos++
                        raw.add(MathNode.Token(TokenKind.VARIABLE, ch.toString()))
                    }
                }
            }
            return RowNode(raw)
        }

        private fun parseBackslashCommand(): List<MathNode> {
            pos++ // consume '\'
            val start = pos
            while (pos < src.length && src[pos].isLetter()) pos++
            val cmd = src.substring(start, pos)
            return when (cmd) {
                "frac" -> {
                    val num = parseBracedArg()
                    val den = parseBracedArg()
                    listOf(MathNode.Fraction(num, den))
                }

                "sqrt" -> {
                    skipSpaces()
                    if (pos < src.length && src[pos] == '[') {
                        pos++
                        val deg = parseRow(setOf(']'))
                        if (pos < src.length && src[pos] == ']') pos++
                        val rad = parseBracedArg()
                        listOf(MathNode.NthRoot(deg, rad))
                    } else {
                        listOf(MathNode.Sqrt(parseBracedArg()))
                    }
                }

                "pi" -> listOf(MathNode.Token(TokenKind.CONSTANT, "π"))
                "e" -> listOf(MathNode.Token(TokenKind.CONSTANT, "e"))
                "i" -> listOf(MathNode.Token(TokenKind.CONSTANT, "i"))
                "infty", "inf" -> listOf(MathNode.Token(TokenKind.CONSTANT, "∞"))
                "cdot", "times" -> listOf(MathNode.Token(TokenKind.OPERATOR, "·"))
                "div" -> listOf(MathNode.Token(TokenKind.OPERATOR, "÷"))
                "le", "leq" -> listOf(MathNode.Token(TokenKind.RELATION, "≤"))
                "ge", "geq" -> listOf(MathNode.Token(TokenKind.RELATION, "≥"))
                "ne", "neq" -> listOf(MathNode.Token(TokenKind.RELATION, "≠"))
                "left", "right" -> emptyList()
                "" -> emptyList()
                else -> listOf(MathNode.Token(TokenKind.VARIABLE, cmd))
            }
        }

        private fun parseBracedArg(): RowNode {
            skipSpaces()
            if (pos < src.length && src[pos] == '{') {
                pos++
                val inner = parseRow(setOf('}'))
                if (pos < src.length && src[pos] == '}') pos++
                return inner
            }
            return parsePrimaryAsRow()
        }

        private fun parseNumberTokens(): List<MathNode> {
            val out = mutableListOf<MathNode>()
            while (pos < src.length && src[pos].isDigit()) {
                out.add(MathNode.Token(TokenKind.DIGIT, src[pos].toString()))
                pos++
            }
            if (pos < src.length && src[pos] == '.' && pos + 1 < src.length && src[pos + 1].isDigit()) {
                out.add(MathNode.Token(TokenKind.DECIMAL, "."))
                pos++
                while (pos < src.length && src[pos].isDigit()) {
                    out.add(MathNode.Token(TokenKind.DIGIT, src[pos].toString()))
                    pos++
                }
            }
            return out
        }

        private fun parseRelation(): MathNode {
            val first = src[pos++]
            if (pos < src.length && src[pos] == '=') {
                pos++
                val sym = when (first) {
                    '<' -> "≤"
                    '>' -> "≥"
                    '!' -> "≠"
                    else -> "="
                }
                // Check for protocol prefix relation like `=({lhs},{rhs})`
                if (first == '=' && pos < src.length && src[pos] == '(') {
                    return MathNode.Token(TokenKind.RELATION, "=")
                }
                return MathNode.Token(TokenKind.RELATION, sym)
            }
            // Handle protocol prefix `=({a},{b})`, `<({a},{b})`, etc.
            skipSpaces()
            if (pos < src.length && src[pos] == '(' && peekIsBracedCall()) {
                val args = parseCallArgs()
                if (args.size == 2) {
                    val sym = first.toString()
                    val combined = args[0].children + MathNode.Token(TokenKind.RELATION, sym) + args[1].children
                    return MathNode.Parens(RowNode(combined))
                }
            }
            return MathNode.Token(TokenKind.RELATION, first.toString())
        }

        private fun peekIsBracedCall(): Boolean {
            var i = pos + 1
            while (i < src.length && src[i].isWhitespace()) i++
            return i < src.length && src[i] == '{'
        }

        private fun parseIdentifierOrCall(): List<MathNode> {
            val start = pos
            while (pos < src.length && (src[pos].isLetterOrDigit() || src[pos] == '_')) pos++
            val ident = src.substring(start, pos)

            skipSpaces()
            if (ident in KNOWN_FUNCS && pos < src.length && src[pos] == '(') {
                val args = parseCallArgs()
                return listOf(buildStructuredCall(ident, args))
            }

            return when (ident) {
                "pi" -> listOf(MathNode.Token(TokenKind.CONSTANT, "π"))
                "inf", "infty" -> listOf(MathNode.Token(TokenKind.CONSTANT, "∞"))
                else -> splitIdentifierTokens(ident)
            }
        }

        private fun splitIdentifierTokens(ident: String): List<MathNode> {
            // Keep subscripted names (`a_1`) intact; split unsubscripted letter+digit chunks (`x2` -> `x`, `2`).
            if ('_' in ident) return listOf(MathNode.Token(TokenKind.VARIABLE, ident))
            val firstDigitIdx = ident.indexOfFirst { it.isDigit() }
            if (firstDigitIdx > 0 && ident.substring(firstDigitIdx).all { it.isDigit() }) {
                val letters = ident.substring(0, firstDigitIdx)
                val digits = ident.substring(firstDigitIdx).map { MathNode.Token(TokenKind.DIGIT, it.toString()) }
                val head = if (letters.length in 2..3 && letters != "sin" && letters != "cos" && letters != "tan" && letters != "log") {
                    letters.map { MathNode.Token(TokenKind.VARIABLE, it.toString()) }
                } else {
                    listOf(MathNode.Token(TokenKind.VARIABLE, letters))
                }
                return head + digits
            }
            if (ident.length in 2..3 && ident.all { it.isLetter() } && ident != "sin" && ident != "cos" && ident != "tan" && ident != "log") {
                return ident.map { MathNode.Token(TokenKind.VARIABLE, it.toString()) }
            }
            return listOf(MathNode.Token(TokenKind.VARIABLE, ident))
        }

        private fun parseCallArgs(): List<RowNode> {
            if (pos >= src.length || src[pos] != '(') return emptyList()
            pos++ // consume '('
            val args = mutableListOf<RowNode>()
            while (pos < src.length) {
                skipSpaces()
                if (pos < src.length && src[pos] == ')') {
                    pos++
                    break
                }
                val arg = parseRow(setOf(',', ')'))
                args.add(arg)
                if (pos < src.length && src[pos] == ',') {
                    pos++
                } else if (pos < src.length && src[pos] == ')') {
                    pos++
                    break
                }
            }
            return args
        }

        private fun buildStructuredCall(name: String, args: List<RowNode>): MathNode = when (name) {
            "frac" -> MathNode.Fraction(
                num = args.getOrElse(0) { RowNode() },
                den = args.getOrElse(1) { RowNode() },
            )

            "sqrt", "root2" -> MathNode.Sqrt(args.getOrElse(0) { RowNode() })
            "root" -> MathNode.NthRoot(
                degree = args.getOrElse(0) { RowNode() },
                radicand = args.getOrElse(1) { RowNode() },
            )

            "abs" -> MathNode.Abs(args.getOrElse(0) { RowNode() })
            "system" -> {
                val rows = args.map { unwrapSingleParens(it) }
                MathNode.SystemNode(if (rows.size >= 2) rows else rows + List(2 - rows.size) { RowNode() })
            }

            "derivation_diff" -> MathNode.DerivNode(
                variable = args.getOrElse(0) { RowNode(listOf(MathNode.Token(TokenKind.VARIABLE, "x"))) },
                body = args.getOrElse(1) { RowNode() },
            )

            "log" -> if (args.size == 2) {
                // Wire protocol is log({arg},{base}); editor slot 0 is base (left), slot 1 is arg (right).
                MathNode.FuncCall("log", listOf(args[1], args[0]))
            } else {
                MathNode.FuncCall("log", if (args.isEmpty()) listOf(RowNode()) else args)
            }

            "lim", "lim_left", "lim_right" -> MathNode.LimitNode(
                variable = args.getOrElse(0) { RowNode(listOf(MathNode.Token(TokenKind.VARIABLE, "x"))) },
                target = args.getOrElse(1) { RowNode() },
                body = args.getOrElse(2) { RowNode() },
                direction = when (name) {
                    "lim_left" -> LimitDirection.LEFT
                    "lim_right" -> LimitDirection.RIGHT
                    else -> LimitDirection.BOTH
                },
            )

            "integral" -> MathNode.IntegralNode(
                body = args.getOrElse(0) { RowNode() },
                variable = args.getOrElse(1) { RowNode(listOf(MathNode.Token(TokenKind.VARIABLE, "x"))) },
            )

            "integral_def" -> MathNode.IntegralNode(
                lower = args.getOrElse(0) { RowNode() },
                upper = args.getOrElse(1) { RowNode() },
                body = args.getOrElse(2) { RowNode() },
                variable = args.getOrElse(3) { RowNode(listOf(MathNode.Token(TokenKind.VARIABLE, "x"))) },
            )

            else -> MathNode.FuncCall(name, if (args.isEmpty()) listOf(RowNode()) else args)
        }

        private fun unwrapSingleParens(row: RowNode): RowNode {
            if (row.size == 1 && row.children[0] is MathNode.Parens) {
                return (row.children[0] as MathNode.Parens).inner
            }
            return row
        }

        private fun parsePrimaryAsRow(): RowNode {
            skipSpaces()
            if (pos >= src.length) return RowNode()
            val ch = src[pos]
            return when {
                ch == '(' -> {
                    pos++
                    val inner = parseRow(setOf(')'))
                    if (pos < src.length && src[pos] == ')') pos++
                    inner
                }

                ch == '{' -> {
                    pos++
                    val inner = parseRow(setOf('}'))
                    if (pos < src.length && src[pos] == '}') pos++
                    inner
                }

                ch == '\\' -> RowNode(parseBackslashCommand())
                ch == '-' || ch == '−' -> {
                    pos++
                    val rest = parsePrimaryAsRow()
                    RowNode(listOf(MathNode.Token(TokenKind.OPERATOR, "−")) + rest.children)
                }

                ch.isDigit() -> RowNode(parseNumberTokens())
                ch.isLetter() -> RowNode(parseIdentifierOrCall())
                else -> {
                    pos++
                    RowNode(listOf(MathNode.Token(TokenKind.VARIABLE, ch.toString())))
                }
            }
        }

        private fun parseFractionDenominator(): RowNode {
            skipSpaces()
            if (pos >= src.length) return RowNode()
            val primary = parsePrimaryAsRow()
            // Handle exponent attached to denominator like `1/x^2`
            skipSpaces()
            if (pos < src.length && src[pos] == '^') {
                pos++
                val exp = parsePrimaryAsRow()
                return RowNode(listOf(MathNode.Power(primary, exp)))
            }
            return primary
        }

        private fun popPowerBase(raw: MutableList<MathNode>): RowNode {
            if (raw.isEmpty()) return RowNode()
            val last = raw.removeAt(raw.lastIndex)
            if (last is MathNode.Token && (last.kind == TokenKind.DIGIT || last.kind == TokenKind.DECIMAL)) {
                val digits = mutableListOf<MathNode>(last)
                while (raw.isNotEmpty()) {
                    val prev = raw.last()
                    if (prev is MathNode.Token && (prev.kind == TokenKind.DIGIT || prev.kind == TokenKind.DECIMAL)) {
                        digits.add(0, raw.removeAt(raw.lastIndex))
                    } else {
                        break
                    }
                }
                return RowNode(digits)
            }
            return RowNode(listOf(last))
        }

        private fun popFractionNumerator(raw: MutableList<MathNode>): RowNode {
            if (raw.isEmpty()) return RowNode()
            val collected = mutableListOf<MathNode>()
            while (raw.isNotEmpty()) {
                val prev = raw.last()
                if (prev is MathNode.Token && (prev.kind == TokenKind.RELATION || prev.kind == TokenKind.COMMA || prev.kind == TokenKind.OPERATOR)) {
                    break
                }
                collected.add(0, raw.removeAt(raw.lastIndex))
            }
            if (collected.size == 1 && collected[0] is MathNode.Parens) {
                return (collected[0] as MathNode.Parens).inner
            }
            return RowNode(collected)
        }

        private fun skipSpaces(): Boolean {
            val start = pos
            while (pos < src.length && src[pos].isWhitespace()) pos++
            return pos > start
        }
    }
}
