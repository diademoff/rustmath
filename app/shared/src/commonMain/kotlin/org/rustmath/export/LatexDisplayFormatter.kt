package org.rustmath.export

import org.rustmath.model.AtomKindDto
import org.rustmath.model.BinomKindDto
import org.rustmath.model.DelimKindDto
import org.rustmath.model.DisplayNodeDto
import org.rustmath.model.DisplayNodeKindDto
import org.rustmath.model.EndpointDto
import org.rustmath.model.IntervalItemDto
import org.rustmath.model.LimitDirDto
import org.rustmath.model.MatrixDelimDto
import org.rustmath.model.RelOpDto
import org.rustmath.model.StackDelimDto
import org.rustmath.model.TextSpanDto
import org.rustmath.model.UnaryOpDto

/** Converts the read-only display tree into a deterministic LaTeX fragment. */
internal object LatexDisplayFormatter {
    fun node(node: DisplayNodeDto): String = when (val kind = node.node) {
        is DisplayNodeKindDto.Atom -> atom(kind)
        is DisplayNodeKindDto.Sub -> "{${node(kind.base)}}_{${node(kind.index)}}"
        is DisplayNodeKindDto.Unary -> unary(kind)
        is DisplayNodeKindDto.PlusMinus -> "${node(kind.left)} \\pm ${node(kind.right)}"
        is DisplayNodeKindDto.Add -> kind.terms.mapIndexed { index, term -> addTerm(index, term) }.joinToString("")
        is DisplayNodeKindDto.Mul -> kind.factors.joinToString(" \\cdot ") { node(it) }
        is DisplayNodeKindDto.Frac -> "\\frac{${node(kind.num)}}{${node(kind.den)}}"
        is DisplayNodeKindDto.Mixed -> "${node(kind.whole)}\\frac{${node(kind.num)}}{${node(kind.den)}}"
        is DisplayNodeKindDto.Pow -> "{${node(kind.base)}}^{${node(kind.exp)}}"
        is DisplayNodeKindDto.Root -> root(kind)
        is DisplayNodeKindDto.Delimited -> delimited(kind)
        is DisplayNodeKindDto.Func -> func(kind)
        is DisplayNodeKindDto.Deriv -> deriv(kind)
        is DisplayNodeKindDto.Prime -> node(kind.base) + "'".repeat(kind.order.coerceAtLeast(1))
        is DisplayNodeKindDto.Limit -> limit(kind)
        is DisplayNodeKindDto.Integral -> integral(kind)
        is DisplayNodeKindDto.EvalBar ->
            "\\left.${node(kind.body)}\\right|_{${node(kind.lower)}}^{${node(kind.upper)}}"
        is DisplayNodeKindDto.Sigma ->
            "\\sum_{${kind.variable}=${node(kind.lower)}}^{${node(kind.upper)}} ${node(kind.body)}"
        is DisplayNodeKindDto.Matrix -> matrix(kind)
        is DisplayNodeKindDto.Stack -> stack(kind)
        is DisplayNodeKindDto.IntervalSet -> kind.items.joinToString(" \\cup ") { interval(it) }
        is DisplayNodeKindDto.Binom -> binom(kind)
        is DisplayNodeKindDto.Rel -> "${node(kind.left)} ${relOp(kind.op)} ${node(kind.right)}"
    }

    fun spans(spans: List<TextSpanDto>): String = spans.joinToString("") { span ->
        when (span) {
            is TextSpanDto.Text -> escape(span.text)
            is TextSpanDto.Math -> "\$${node(span.display)}\$"
        }
    }

    fun escape(text: String): String = buildString {
        text.forEach { append(ESCAPES[it] ?: it) }
    }

    private fun atom(kind: DisplayNodeKindDto.Atom): String = when (kind.kind) {
        AtomKindDto.CONST -> when (kind.text) {
            "pi", "π" -> "\\pi"
            "e" -> "e"
            "i" -> "i"
            "inf", "∞" -> "\\infty"
            else -> escape(kind.text)
        }
        else -> kind.text
    }

    private fun unary(kind: DisplayNodeKindDto.Unary): String = when (kind.op) {
        UnaryOpDto.NEG -> "-${node(kind.arg)}"
        UnaryOpDto.PLUS_MINUS -> "\\pm ${node(kind.arg)}"
        UnaryOpDto.FACTORIAL -> "${node(kind.arg)}!"
        UnaryOpDto.OVERLINE -> "\\overline{${node(kind.arg)}}"
        UnaryOpDto.PERCENT -> "${node(kind.arg)}\\%"
    }

    private fun addTerm(index: Int, term: DisplayNodeDto): String {
        val negated = (term.node as? DisplayNodeKindDto.Unary)?.takeIf { it.op == UnaryOpDto.NEG }
        if (negated == null) return if (index == 0) node(term) else " + ${node(term)}"
        return if (index == 0) "-${node(negated.arg)}" else " - ${node(negated.arg)}"
    }

    private fun root(kind: DisplayNodeKindDto.Root): String = kind.degree
        ?.let { "\\sqrt[${node(it)}]{${node(kind.radicand)}}" }
        ?: "\\sqrt{${node(kind.radicand)}}"

    private fun delimited(kind: DisplayNodeKindDto.Delimited): String =
        if (kind.kind == DelimKindDto.ABS) {
            "\\left|${node(kind.inner)}\\right|"
        } else {
            "\\left(${node(kind.inner)}\\right)"
        }

    private fun func(kind: DisplayNodeKindDto.Func): String {
        val base = kind.base?.let { "_{${node(it)}}" }.orEmpty()
        val exp = kind.exp?.let { "^{${node(it)}}" }.orEmpty()
        val order = if (kind.order > 0) "^{(${kind.order})}" else ""
        val args = kind.args.joinToString(", ") { node(it) }
        val head = if (kind.order > 0 && kind.name.length == 1) {
            escape(kind.name)
        } else {
            "\\operatorname{${escape(kind.name)}}"
        }
        return "$head$base$exp$order\\left($args\\right)"
    }

    private fun deriv(kind: DisplayNodeKindDto.Deriv): String {
        val variable = kind.variable ?: "x"
        val order = kind.order.coerceAtLeast(1)
        val head = if (order == 1) {
            "\\frac{d}{d $variable}"
        } else {
            "\\frac{d^{$order}}{d $variable^{$order}}"
        }
        return "$head ${node(kind.body)}"
    }

    private fun limit(kind: DisplayNodeKindDto.Limit): String {
        val mark = when (kind.dir) {
            LimitDirDto.LEFT -> "^{-}"
            LimitDirDto.RIGHT -> "^{+}"
            LimitDirDto.BOTH -> ""
        }
        return "\\lim_{${kind.variable ?: "x"} \\to ${node(kind.point)}$mark} ${node(kind.body)}"
    }

    private fun integral(kind: DisplayNodeKindDto.Integral): String {
        val lower = kind.lower?.let { "_{${node(it)}}" }.orEmpty()
        val upper = kind.upper?.let { "^{${node(it)}}" }.orEmpty()
        val differential = kind.variable?.let { "\\,d$it" }.orEmpty()
        return "\\int$lower$upper ${node(kind.body)}$differential"
    }

    private fun matrix(kind: DisplayNodeKindDto.Matrix): String {
        val body = kind.rows.joinToString(" \\\\ ") { row -> row.joinToString(" & ") { node(it) } }
        val augmented = kind.augmentedCol
        if (augmented != null) {
            val columns = kind.rows.maxOfOrNull { it.size } ?: 0
            val spec = (0 until columns).joinToString("") { index ->
                if (index == augmented) "|c" else "c"
            }
            return "\\left[\\begin{array}{$spec}$body\\end{array}\\right]"
        }
        val env = if (kind.delim == MatrixDelimDto.BAR) "vmatrix" else "bmatrix"
        return "\\begin{$env}$body\\end{$env}"
    }

    private fun stack(kind: DisplayNodeKindDto.Stack): String {
        val body = kind.rows.joinToString(" \\\\ ") { node(it) }
        return when (kind.delim) {
            StackDelimDto.BRACE -> "\\begin{cases}$body\\end{cases}"
            StackDelimDto.BRACKET -> "\\left[\\begin{array}{l}$body\\end{array}\\right]"
            StackDelimDto.NONE -> "\\begin{matrix}$body\\end{matrix}"
        }
    }

    private fun interval(item: IntervalItemDto): String =
        "${lowerEndpoint(item.lower)}, ${upperEndpoint(item.upper)}"

    private fun lowerEndpoint(endpoint: EndpointDto): String = when (endpoint) {
        is EndpointDto.Finite -> "${if (endpoint.inclusive) "[" else "("}${node(endpoint.value)}"
        EndpointDto.NegInf -> "(-\\infty"
        EndpointDto.PosInf -> "(+\\infty"
    }

    private fun upperEndpoint(endpoint: EndpointDto): String = when (endpoint) {
        is EndpointDto.Finite -> "${node(endpoint.value)}${if (endpoint.inclusive) "]" else ")"}"
        EndpointDto.NegInf -> "-\\infty)"
        EndpointDto.PosInf -> "+\\infty)"
    }

    private fun binom(kind: DisplayNodeKindDto.Binom): String = when (kind.kind) {
        BinomKindDto.CHOOSE -> "\\binom{${node(kind.n)}}{${node(kind.r)}}"
        BinomKindDto.PERM -> "P(${node(kind.n)},${node(kind.r)})"
    }

    private fun relOp(op: RelOpDto): String = when (op) {
        RelOpDto.EQ -> "="
        RelOpDto.NEQ -> "\\neq"
        RelOpDto.LT -> "<"
        RelOpDto.LE -> "\\le"
        RelOpDto.GT -> ">"
        RelOpDto.GE -> "\\ge"
    }

    private val ESCAPES = mapOf(
        '\\' to "\\textbackslash{}",
        '&' to "\\&",
        '%' to "\\%",
        '$' to "\\$",
        '#' to "\\#",
        '_' to "\\_",
        '{' to "\\{",
        '}' to "\\}",
        '~' to "\\textasciitilde{}",
        '^' to "\\textasciicircum{}",
    )
}
