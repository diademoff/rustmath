package org.rustmath.editor.io

import org.rustmath.editor.analysis.RowAnalyzer
import org.rustmath.editor.model.BinomKind
import org.rustmath.editor.model.LimitDirection
import org.rustmath.editor.model.MathNode
import org.rustmath.editor.model.RowNode
import org.rustmath.editor.model.TokenKind
import org.rustmath.editor.model.lparenToken
import org.rustmath.editor.model.postfixToken
import org.rustmath.editor.model.rparenToken

/**
 * Maps recognized protocol/plaintext function calls into structured AST v2 [MathNode] lists.
 */
internal object AstCallBuilders {
    val KNOWN_FUNCS = setOf(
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

    fun build(name: String, args: List<RowNode>): List<MathNode> = when (name) {
        "frac" -> listOf(
            MathNode.Fraction(
                num = args.getOrElse(0) { RowNode() },
                den = args.getOrElse(1) { RowNode() },
            ),
        )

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

        "mat" -> listOf(buildMatrix(args))

        "factorial" -> buildPostfixNodes(args.getOrElse(0) { RowNode() }, listOf(postfixToken("!")))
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

        "derivation_diff" -> listOf(
            MathNode.DerivNode(
                variable = args.getOrElse(0) { RowNode(listOf(MathNode.Token(TokenKind.VARIABLE, "x"))) },
                body = args.getOrElse(1) { RowNode() },
            ),
        )

        "log" -> if (args.size == 2) {
            // Wire protocol is log({arg},{base}); editor slot 0 is base (left), slot 1 is arg (right).
            listOf(MathNode.FuncCall("log", listOf(args[1], args[0])))
        } else {
            listOf(MathNode.FuncCall("log", if (args.isEmpty()) listOf(RowNode()) else args))
        }

        "lim", "lim_left", "lim_right" -> listOf(
            MathNode.LimitNode(
                variable = args.getOrElse(0) { RowNode(listOf(MathNode.Token(TokenKind.VARIABLE, "x"))) },
                target = args.getOrElse(1) { RowNode() },
                body = args.getOrElse(2) { RowNode() },
                direction = when (name) {
                    "lim_left" -> LimitDirection.LEFT
                    "lim_right" -> LimitDirection.RIGHT
                    else -> LimitDirection.BOTH
                },
            ),
        )

        "integral" -> listOf(
            MathNode.IntegralNode(
                lower = null,
                upper = null,
                body = args.getOrElse(0) { RowNode() },
                variable = args.getOrElse(1) { RowNode(listOf(MathNode.Token(TokenKind.VARIABLE, "x"))) },
            ),
        )

        "integral_def" -> listOf(
            MathNode.IntegralNode(
                lower = args.getOrElse(0) { RowNode() },
                upper = args.getOrElse(1) { RowNode() },
                body = args.getOrElse(2) { RowNode() },
                variable = args.getOrElse(3) { RowNode(listOf(MathNode.Token(TokenKind.VARIABLE, "x"))) },
            ),
        )

        else -> listOf(MathNode.FuncCall(name, if (args.isEmpty()) listOf(RowNode()) else args))
    }

    private fun buildMatrix(args: List<RowNode>): MathNode {
        val parsedRows = args.mapNotNull { row ->
            val only = row.children.singleOrNull() as? MathNode.FuncCall
            if (only != null && only.name == "mat_row" && only.args.isNotEmpty()) only.args else null
        }
        if (parsedRows.isEmpty()) {
            return MathNode.FuncCall("mat", if (args.isEmpty()) listOf(RowNode()) else args)
        }
        val maxCols = parsedRows.maxOf { it.size }.coerceAtLeast(1)
        val uniform = parsedRows.map { r ->
            if (r.size == maxCols) r else r + List(maxCols - r.size) { RowNode() }
        }
        return MathNode.MatrixNode(uniform)
    }

    private fun buildPostfixNodes(arg: RowNode, suffix: List<MathNode>): List<MathNode> {
        if (arg.isEmpty) return suffix
        val needsWrap = needsParenWrap(arg)
        return if (needsWrap) {
            listOf(lparenToken()) + arg.children + rparenToken() + suffix
        } else {
            arg.children + suffix
        }
    }

    private fun needsParenWrap(row: RowNode): Boolean {
        if (row.size == 1) {
            val only = row.children[0]
            return only is MathNode.Fraction || only is MathNode.Root
        }
        if (row.children.all { it is MathNode.Token && (it.kind == TokenKind.DIGIT || it.kind == TokenKind.DECIMAL) }) {
            return false
        }
        return !RowAnalyzer.analyze(row).isOuterMatchedPair(0, row.size)
    }

    private fun unwrapOuterParens(row: RowNode): RowNode =
        if (RowAnalyzer.analyze(row).isOuterMatchedPair(0, row.size)) {
            RowNode(row.children.subList(1, row.size - 1))
        } else {
            row
        }
}
