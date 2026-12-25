package org.rustmath.editor.io

import org.rustmath.editor.analysis.RowAnalyzer
import org.rustmath.editor.model.BinomKind
import org.rustmath.editor.model.LimitDirection
import org.rustmath.editor.model.MathNode
import org.rustmath.editor.model.RowNode
import org.rustmath.editor.model.TokenKind
import org.rustmath.editor.model.digitToken
import org.rustmath.editor.model.lparenToken
import org.rustmath.editor.model.postfixToken
import org.rustmath.editor.model.rparenToken
import org.rustmath.editor.model.varToken

/**
 * Maps recognized protocol/plaintext function calls into structured AST v2 prefix heads & nodes.
 */
internal object AstCallBuilders {
    val FUNCTION_SYMBOLS = setOf("f", "g", "h")

    val RU_FUNC_ALIASES = mapOf(
        "tg" to "tan",
        "ctg" to "cot",
        "arcsin" to "asin",
        "arccos" to "acos",
        "arctg" to "atan",
        "arcctg" to "acot",
        "lg" to "log10",
        "Re" to "real",
        "Im" to "imag",
    )

    val PREFIX_FUNC_NAMES = setOf(
        "ln", "log10", "log", "exp",
        "sin", "cos", "tan", "cot", "sec", "csc",
        "asin", "acos", "atan", "acot", "asec", "acsc",
        "sinh", "cosh", "tanh", "coth", "sech", "csch",
        "asinh", "acosh", "atanh", "acoth", "asech", "acsch",
        "det", "real", "imag", "conj",
        "gcd", "lcm", "mod", "prime_factor", "factor", "polydiv",
        "grad", "taylor", "maclaurin", "laplace", "ilaplace",
        "lu", "qr", "gram_schmidt", "nullspace", "colspace",
        "dot", "cross",
        "floor", "ceil", "eval_at", "compare_real", "union_ineq",
        "poly_deg", "poly_rem", "chain_eq", "set_eq",
    ) + LatexCompetitionNormalizer.WIRE_CALLS

    val MULTI_ARG_FUNCS = setOf(
        "eval_at", "compare_real", "union_ineq", "poly_deg", "poly_rem", "chain_eq", "set_eq",
        "gcd", "lcm", "mod", "polydiv", "grad", "taylor", "maclaurin", "laplace", "ilaplace",
        "dot", "cross",
    ) + LatexCompetitionNormalizer.WIRE_CALLS

    val KNOWN_FUNCS = PREFIX_FUNC_NAMES + RU_FUNC_ALIASES.keys + setOf(
        "sqrt", "root2", "root", "abs",
        "frac", "mfrac", "system", "lim", "lim_left", "lim_right",
        "integral", "integral_def",
        "derivation_diff", "nderivation_diff", "derivation_prime", "derivation2_prime",
        "sigma_def", "mat", "mat_row",
        "factorial", "percent", "choose", "permutation", "deg",
        "function", "eval_expr", "evaluate_expr",
    )

    fun canonicalFuncName(raw: String): String = RU_FUNC_ALIASES[raw] ?: raw

    fun maxArgs(raw: String): Int = when (canonicalFuncName(raw)) {
        "frac", "root", "log", "choose", "permutation", "function", "integral", "derivation_diff", "compare_real" -> 2
        "mfrac", "lim", "lim_left", "lim_right", "nderivation_diff", "eval_expr", "evaluate_expr" -> 3
        "sigma_def", "integral_def" -> 4
        "system", "mat", "mat_row", in MULTI_ARG_FUNCS -> 4096
        else -> 1
    }

    fun build(rawName: String, args: List<RowNode>): List<MathNode> = when (val name = canonicalFuncName(rawName)) {
        "frac" -> listOf(
            MathNode.Fraction(
                num = args.getOrElse(0) { RowNode() },
                den = args.getOrElse(1) { RowNode() },
            ),
        )

        "mfrac" -> if (args.size >= 3) {
            listOf(MathNode.MixedFraction(whole = args[0], num = args[1], den = args[2]))
        } else {
            listOf(MathNode.Fraction(num = args.getOrElse(0) { RowNode() }, den = args.getOrElse(1) { RowNode() }))
        }

        "sqrt", "root2" -> listOf(MathNode.Root(degree = null, radicand = args.getOrElse(0) { RowNode() }))
        "root" -> listOf(
            MathNode.Root(
                degree = args.getOrElse(0) { RowNode() },
                radicand = args.getOrElse(1) { RowNode() },
            ),
        )

        "abs" -> listOf(MathNode.Abs(args.getOrElse(0) { RowNode() }))
        "choose" -> listOf(
            MathNode.Binom(
                kind = BinomKind.CHOOSE,
                n = args.getOrElse(0) { RowNode() },
                k = args.getOrElse(1) { RowNode() },
            ),
        )

        "permutation" -> listOf(
            MathNode.Binom(
                kind = BinomKind.PERMUTATION,
                n = args.getOrElse(0) { RowNode() },
                k = args.getOrElse(1) { RowNode() },
            ),
        )

        "union_ineq" -> listOf(
            MathNode.SystemNode(
                rows = args.ifEmpty { listOf(RowNode()) },
                isUnion = true,
            ),
        )

        "mat" -> listOf(buildMatrix(args))
        "mat_row" -> {
            if (args.size > MathNode.MatrixNode.MAX_DIM) throw PasteLimitExceeded()
            listOf(MathNode.MatrixNode(listOf(args.ifEmpty { listOf(RowNode()) })))
        }

        "factorial" -> buildPostfixNodes(args.getOrElse(0) { RowNode() }, listOf(postfixToken("!")))
        "percent" -> buildPostfixNodes(args.getOrElse(0) { RowNode() }, listOf(postfixToken("%")))
        "deg" -> buildPostfixNodes(args.getOrElse(0) { RowNode() }, listOf(postfixToken("°")))
        "derivation_prime" -> buildPostfixNodes(args.getOrElse(0) { RowNode() }, listOf(postfixToken("′")))
        "derivation2_prime" -> buildPostfixNodes(
            args.getOrElse(0) { RowNode() },
            listOf(postfixToken("′"), postfixToken("′")),
        )

        "system" -> {
            val rows = args.map(::unwrapOuterParens)
            val padded = if (rows.size >= 2) rows else rows + List(2 - rows.size) { RowNode() }
            listOf(MathNode.SystemNode(padded))
        }

        "derivation_diff" -> {
            val variable = args.getOrElse(0) { RowNode(listOf(varToken("x"))) }
            val body = args.getOrElse(1) { RowNode() }
            listOf(MathNode.DerivHead(order = null, variable = variable), lparenToken()) + body.children + rparenToken()
        }

        "nderivation_diff" -> {
            val variable = args.getOrElse(0) { RowNode(listOf(varToken("x"))) }
            val order = args.getOrElse(1) { RowNode(listOf(digitToken('2'))) }
            val body = args.getOrElse(2) { RowNode() }
            listOf(MathNode.DerivHead(order = order, variable = variable), lparenToken()) + body.children + rparenToken()
        }

        "lim", "lim_left", "lim_right" -> {
            val variable = args.getOrElse(0) { RowNode(listOf(varToken("x"))) }
            val target = args.getOrElse(1) { RowNode() }
            val body = args.getOrElse(2) { RowNode() }
            val dir = when (name) {
                "lim_left" -> LimitDirection.LEFT
                "lim_right" -> LimitDirection.RIGHT
                else -> LimitDirection.BOTH
            }
            listOf(MathNode.LimitHead(variable, target, dir), lparenToken()) + body.children + rparenToken()
        }

        "sigma_def" -> {
            val variable = args.getOrElse(0) { RowNode(listOf(varToken("k"))) }
            val lower = args.getOrElse(1) { RowNode(listOf(digitToken('1'))) }
            val upper = args.getOrElse(2) { RowNode() }
            val body = args.getOrElse(3) { RowNode() }
            listOf(MathNode.SigmaHead(variable, lower, upper), lparenToken()) + body.children + rparenToken()
        }

        "integral" -> listOf(
            MathNode.IntegralNode(
                lower = null,
                upper = null,
                body = args.getOrElse(0) { RowNode() },
                variable = args.getOrElse(1) { RowNode(listOf(varToken("x"))) },
            ),
        )

        "integral_def" -> listOf(
            MathNode.IntegralNode(
                lower = args.getOrElse(0) { RowNode() },
                upper = args.getOrElse(1) { RowNode() },
                body = args.getOrElse(2) { RowNode() },
                variable = args.getOrElse(3) { RowNode(listOf(varToken("x"))) },
            ),
        )

        "log" -> if (args.size == 2) {
            // Wire protocol is log({arg},{base}); editor representation is `log_[base](arg)`.
            listOf(MathNode.FuncHead("log"), MathNode.Sub(args[1]), lparenToken()) + args[0].children + rparenToken()
        } else {
            val arg = args.getOrElse(0) { RowNode() }
            listOf(MathNode.FuncHead("log10"), lparenToken()) + arg.children + rparenToken()
        }

        "function" -> {
            val fn = args.getOrElse(0) { RowNode(listOf(varToken("y"))) }
            val arg = args.getOrElse(1) { RowNode() }
            val symbol = (fn.children.singleOrNull() as? MathNode.Token)?.text
            val head = if (symbol != null && symbol in FUNCTION_SYMBOLS) {
                listOf(MathNode.FuncHead(symbol))
            } else fn.children
            head + lparenToken() + arg.children + rparenToken()
        }

        "eval_expr", "evaluate_expr" -> {
            val fn = args.getOrElse(0) { RowNode(listOf(varToken("y"))) }
            val orderText = (args.getOrNull(1)?.children?.singleOrNull() as? MathNode.Token)?.text
            val order = orderText?.toIntOrNull()?.coerceIn(1, 2) ?: 1
            val arg = args.getOrElse(2) { RowNode() }
            val primes = List(order) { postfixToken("′") }
            fn.children + primes + lparenToken() + arg.children + rparenToken()
        }

        else -> {
            if (name in MULTI_ARG_FUNCS && args.size > 1) {
                val joined = mutableListOf<MathNode>()
                args.forEachIndexed { idx, row ->
                    if (idx > 0) joined.add(MathNode.Token(TokenKind.COMMA, ","))
                    joined.addAll(row.children)
                }
                listOf(MathNode.FuncHead(name), lparenToken()) + joined + rparenToken()
            } else {
                val arg = args.getOrElse(0) { RowNode() }
                listOf(MathNode.FuncHead(name), lparenToken()) + arg.children + rparenToken()
            }
        }
    }

    private fun buildMatrix(args: List<RowNode>): MathNode {
        // Bound both dimensions before padding ragged rows to the longest one.
        if (args.size > MathNode.MatrixNode.MAX_DIM) throw PasteLimitExceeded()
        val parsedRows = args.map { row ->
            val only = row.children.singleOrNull() as? MathNode.MatrixNode
            only?.rows?.singleOrNull() ?: return MathNode.MatrixNode()
        }
        if (parsedRows.isEmpty()) return MathNode.MatrixNode()
        val maxCols = parsedRows.maxOf { it.size }.coerceAtLeast(1)
        val uniform = parsedRows.map { r ->
            if (r.size == maxCols) r else r + List(maxCols - r.size) { RowNode() }
        }
        return MathNode.MatrixNode(uniform)
    }

    private fun buildPostfixNodes(arg: RowNode, suffix: List<MathNode>): List<MathNode> {
        if (arg.isEmpty) return suffix
        return if (needsParenWrap(arg)) {
            listOf(lparenToken()) + arg.children + rparenToken() + suffix
        } else {
            arg.children + suffix
        }
    }

    private fun needsParenWrap(row: RowNode): Boolean {
        if (row.size == 1) {
            val only = row.children[0]
            return only is MathNode.Fraction || only is MathNode.MixedFraction || only is MathNode.Root
        }
        if (row.children.all { it is MathNode.Token && (it.kind == TokenKind.DIGIT || it.kind == TokenKind.DECIMAL) }) {
            return false
        }
        return !RowAnalyzer.analyze(row).isOuterMatchedPair(0, row.size)
    }

    private fun unwrapOuterParens(row: RowNode): RowNode =
        if (RowAnalyzer.analyze(row).isOuterMatchedPair(0, row.size)) {
            RowNode(row.children.subList(1, row.size - 1).toList())
        } else {
            row
        }
}
