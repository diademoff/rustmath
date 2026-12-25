package org.rustmath.editor.io

import org.rustmath.editor.analysis.RowAnalyzer
import org.rustmath.editor.model.MathNode
import org.rustmath.editor.model.RowNode
import org.rustmath.editor.model.TokenKind
import org.rustmath.editor.model.isLParen
import org.rustmath.editor.model.isRParen
import org.rustmath.editor.model.lparenToken
import org.rustmath.editor.model.postfixToken
import org.rustmath.editor.model.rparenToken

/**
 * Lightweight, panic-free parser turning plain infix math, protocol strings, or basic LaTeX
 * into a 2D AST v2 [RowNode] tree with fluid parens and postfix scripts.
 */
object TextToAstParser {
    fun parse(input: String): RowNode = try {
        if (input.length > 65_536) RowNode() else parseInput(input)
    } catch (_: PasteLimitExceeded) {
        RowNode()
    }

    private fun parseInput(input: String): RowNode {
        val trimmed = input.trim()
        if (trimmed.isEmpty()) return RowNode()
        val unwrapped = LatexBoundaries.unwrapProtocol(trimmed)
        val isProtocol = unwrapped != trimmed
        val normalized = if (isProtocol) {
            unwrapped
                .replace("function({eval_at},", "eval_at(")
                .replace("function({compare_real},", "compare_real(")
                .replace("function({union_ineq},", "union_ineq(")
        } else SmartPasteNormalizer.normalizePlaintext(unwrapped)
        val row = Parser(normalized, preserveInlineDivision = isProtocol).parseRow(stopChars = emptySet())
        val result = if (isProtocol) row else SmartPasteNormalizer.expandInequalityChain(row)
        return if (SmartPasteNormalizer.withinBudget(result)) result else RowNode()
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
        return RowNode(cleaned.toList())
    }

    private fun prettifyNode(node: MathNode): MathNode {
        val active = node.activeSlotIndices()
        if (active.isEmpty()) return node
        var current = node
        for (s in active) {
            current = current.withSlot(s, prettifyRow(current.slotAt(s)))
        }
        return current
    }

    private class Parser(
        private val src: String,
        private val preserveInlineDivision: Boolean = false,
        private var depth: Int = 0,
    ) {
        private var pos = 0

        private inline fun nested(block: () -> RowNode): RowNode {
            if (++depth > 128) throw PasteLimitExceeded()
            val result = block()
            depth--
            return result
        }

        fun parseRow(stopChars: Set<Char>): RowNode = nested {
            val raw = mutableListOf<MathNode>()
            while (pos < src.length) {
                val hadSpaces = skipSpaces()
                if (pos >= src.length || src[pos] in stopChars) break

                val ch = src[pos]
                if (hadSpaces && ch.isDigit() && isNumericToken(raw.lastOrNull())) {
                    if (preserveInlineDivision) {
                        // Protocol adjacency binds tighter than division: 6/2 3 = 6/(2·3).
                        raw.add(lparenToken())
                        raw.addAll(parseNumberTokens())
                        raw.add(rparenToken())
                        continue
                    }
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
                        val hasClose = pos < src.length && src[pos] == ')'
                        if (hasClose) pos++
                        raw.add(lparenToken())
                        raw.addAll(inner.children)
                        if (hasClose) raw.add(rparenToken())
                    }

                    ch == ')' -> {
                        pos++
                        raw.add(rparenToken())
                    }

                    ch == '{' -> {
                        pos++
                        val inner = parseRow(setOf('}'))
                        if (pos < src.length && src[pos] == '}') pos++
                        raw.addAll(inner.children)
                    }

                    ch == '^' -> {
                        pos++
                        val exp = parseExponentRow()
                        raw.add(MathNode.Sup(exp))
                    }

                    ch == '/' -> {
                        pos++
                        if (preserveInlineDivision) {
                            raw.add(MathNode.Token(TokenKind.OPERATOR, "÷"))
                        } else {
                            val num = popFractionNumerator(raw)
                            val den = parseFractionDenominator()
                            raw.add(MathNode.Fraction(num, den))
                        }
                    }

                    ch == '!' && !(pos + 1 < src.length && src[pos + 1] == '=') -> {
                        pos++
                        raw.add(postfixToken("!"))
                    }

                    ch == '<' || ch == '>' || ch == '!' || ch == '=' -> raw.addAll(parseRelation(raw.isEmpty()))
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
                        raw.add(postfixToken("′"))
                    }

                    ch == '″' -> {
                        pos++
                        raw.add(postfixToken("′"))
                        raw.add(postfixToken("′"))
                    }

                    ch == '°' || ch == '%' -> {
                        pos++
                        raw.add(postfixToken(ch.toString()))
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
                        raw.add(MathNode.Root(degree = null, radicand = parsePrimaryAsRow()))
                    }

                    ch.isLetter() -> raw.addAll(parseIdentifierOrCall())
                    else -> {
                        pos++
                        raw.add(MathNode.Token(TokenKind.VARIABLE, ch.toString()))
                    }
                }
            }
            RowNode(raw.toList())
        }

        private fun parseBackslashCommand(): List<MathNode> {
            pos++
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
                        listOf(MathNode.Root(degree = deg, radicand = rad))
                    } else {
                        listOf(MathNode.Root(degree = null, radicand = parseBracedArg()))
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
                "left", "right", "" -> emptyList()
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

        private fun parseRelation(prefix: Boolean): List<MathNode> {
            val first = src[pos++]
            val symbol = if (pos < src.length && src[pos] == '=') {
                pos++
                when (first) {
                    '<' -> "≤"
                    '>' -> "≥"
                    '!' -> "≠"
                    else -> "="
                }
            } else first.toString()
            val relation = MathNode.Token(TokenKind.RELATION, symbol)
            // Only a prefix relation can own the following braced protocol arguments.
            if (prefix) {
                skipSpaces()
                if (pos < src.length && src[pos] == '(' && peekIsBracedCall()) {
                    val args = parseCallArgs(2)
                    if (args.size == 2) return args[0].children + relation + args[1].children
                }
            }
            return listOf(relation)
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
            if (ident == "log2" && pos < src.length && src[pos] == '(') {
                val args = parseCallArgs(1)
                val arg = args.getOrElse(0) { RowNode() }
                return listOf(MathNode.FuncHead("log"), MathNode.Sub(RowNode(listOf(MathNode.Token(TokenKind.DIGIT, "2")))), lparenToken()) +
                    arg.children + rparenToken()
            }
            // Handle `log_2(x)` / `log_a(x)` pasted with explicit underscore base.
            if (ident.startsWith("log_") && ident.length > 4) {
                val baseRaw = ident.substring(4)
                val baseRow = Parser(baseRaw, preserveInlineDivision, depth).parseRow(emptySet())
                val head = listOf(MathNode.FuncHead("log"), MathNode.Sub(baseRow))
                return if (pos < src.length && src[pos] == '(') {
                    val args = parseCallArgs(1)
                    val arg = args.getOrElse(0) { RowNode() }
                    head + lparenToken() + arg.children + rparenToken()
                } else {
                    head
                }
            }
            if (ident in AstCallBuilders.KNOWN_FUNCS && pos < src.length && src[pos] == '(') {
                val args = parseCallArgs(AstCallBuilders.maxArgs(ident))
                return AstCallBuilders.build(ident, args)
            }
            val canonicalFn = AstCallBuilders.canonicalFuncName(ident)
            if (canonicalFn == "log") {
                return listOf(MathNode.FuncHead("log10"))
            }
            if (canonicalFn in AstCallBuilders.PREFIX_FUNC_NAMES) {
                return listOf(MathNode.FuncHead(canonicalFn))
            }

            return when (ident) {
                "pi" -> listOf(MathNode.Token(TokenKind.CONSTANT, "π"))
                "inf", "infty" -> listOf(MathNode.Token(TokenKind.CONSTANT, "∞"))
                "phi", "varphi" -> listOf(MathNode.Token(TokenKind.VARIABLE, "φ"))
                "theta", "vartheta" -> listOf(MathNode.Token(TokenKind.VARIABLE, "θ"))
                "alpha" -> listOf(MathNode.Token(TokenKind.VARIABLE, "α"))
                "beta" -> listOf(MathNode.Token(TokenKind.VARIABLE, "β"))
                else -> splitIdentifierTokens(ident)
            }
        }

        private fun splitIdentifierTokens(ident: String): List<MathNode> =
            SmartPasteNormalizer.splitAlnumIdentifier(ident) { subRaw ->
                Parser(subRaw, preserveInlineDivision, depth).parseRow(emptySet())
            }

        private fun parseCallArgs(maxArgs: Int): List<RowNode> {
            if (pos >= src.length || src[pos] != '(') return emptyList()
            pos++
            val args = mutableListOf<RowNode>()
            while (pos < src.length) {
                skipSpaces()
                if (pos < src.length && src[pos] == ')') {
                    pos++
                    break
                }
                val arg = parseRow(setOf(',', ')'))
                args.add(arg)
                if (args.size > maxArgs) throw PasteLimitExceeded()
                if (pos < src.length && src[pos] == ',') {
                    pos++
                } else if (pos < src.length && src[pos] == ')') {
                    pos++
                    break
                }
            }
            return args
        }

        private fun parseExponentRow(): RowNode = nested {
            val primary = parsePrimaryAsRow()
            skipSpaces()
            if (pos < src.length && src[pos] == '^') {
                pos++
                val nested = parseExponentRow()
                return@nested RowNode(primary.children + MathNode.Sup(nested))
            }
            primary
        }

        private fun parsePrimaryAsRow(): RowNode = nested {
            skipSpaces()
            if (pos >= src.length) return@nested RowNode()
            val ch = src[pos]
            when {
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
            val out = primary.children.toMutableList()
            skipSpaces()
            if (pos < src.length && src[pos] == '^') {
                pos++
                out.add(MathNode.Sup(parseExponentRow()))
                skipSpaces()
            }
            if (primary.children.lastOrNull() is MathNode.FuncHead && pos < src.length && src[pos] !in ")}],;=<>+−-*/") {
                val arg = parsePrimaryAsRow()
                out.addAll(arg.children)
                skipSpaces()
                if (pos < src.length && src[pos] == '^') {
                    pos++
                    out.add(MathNode.Sup(parseExponentRow()))
                }
            }
            return RowNode(out)
        }

        private fun popFractionNumerator(raw: MutableList<MathNode>): RowNode {
            if (raw.isEmpty()) return RowNode()
            val row = RowNode(raw.toList())
            val analysis = RowAnalyzer.analyze(row)
            var idx = raw.lastIndex
            while (idx >= 0) {
                val cur = raw[idx]
                if (cur.isRParen()) {
                    val openIdx = analysis.closeToOpen[idx]
                    if (openIdx != null) {
                        idx = openIdx - 1
                        continue
                    }
                    break
                }
                if (cur.isLParen()) break
                if (cur is MathNode.Token && (cur.kind == TokenKind.RELATION || cur.kind == TokenKind.COMMA || cur.kind == TokenKind.OPERATOR)) {
                    break
                }
                idx--
            }
            val start = idx + 1
            if (start >= raw.size) return RowNode()
            val slice = raw.subList(start, raw.size).toList()
            raw.subList(start, raw.size).clear()
            val sliceRow = RowNode(slice)
            return if (RowAnalyzer.analyze(sliceRow).isOuterMatchedPair(0, sliceRow.size)) {
                RowNode(slice.subList(1, slice.size - 1))
            } else {
                sliceRow
            }
        }

        private fun skipSpaces(): Boolean {
            val start = pos
            while (pos < src.length && src[pos].isWhitespace()) pos++
            return pos > start
        }

        private fun isNumericToken(node: MathNode?): Boolean =
            node is MathNode.Token && (node.kind == TokenKind.DIGIT || node.kind == TokenKind.DECIMAL)
    }
}
