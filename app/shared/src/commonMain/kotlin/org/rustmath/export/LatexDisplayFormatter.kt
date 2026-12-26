package org.rustmath.export

import org.rustmath.model.AtomKindDto
import org.rustmath.model.BinomKindDto
import org.rustmath.model.DelimKindDto
import org.rustmath.model.DisplayNodeDto
import org.rustmath.model.DisplayNodeKindDto
import org.rustmath.model.EndpointDto
import org.rustmath.model.IntervalItemDto
import org.rustmath.model.LimitDirDto
import org.rustmath.model.LocaleDto
import org.rustmath.model.MatrixDelimDto
import org.rustmath.model.RelOpDto
import org.rustmath.model.StackDelimDto
import org.rustmath.model.TextSpanDto
import org.rustmath.model.UnaryOpDto
import org.rustmath.ui.math.MathNotation
import org.rustmath.ui.math.ProtocolNotation
import org.rustmath.ui.math.protocolNotation

/** Converts the read-only display tree into a deterministic LaTeX fragment. */
internal object LatexDisplayFormatter {
    fun node(node: DisplayNodeDto, locale: LocaleDto = LocaleDto.EN): String = when (val kind = node.node) {
        is DisplayNodeKindDto.Atom -> atom(kind)
        is DisplayNodeKindDto.Sub -> "{${node(kind.base, locale)}}_{${node(kind.index, locale)}}"
        is DisplayNodeKindDto.Unary -> unary(kind, locale)
        is DisplayNodeKindDto.PlusMinus -> "${node(kind.left, locale)} \\pm ${node(kind.right, locale)}"
        is DisplayNodeKindDto.Add -> kind.terms.mapIndexed { index, term -> addTerm(index, term, locale) }.joinToString("")
        is DisplayNodeKindDto.Mul -> mul(kind.factors, locale)
        is DisplayNodeKindDto.Frac -> "\\frac{${node(kind.num, locale)}}{${node(kind.den, locale)}}"
        is DisplayNodeKindDto.Mixed -> "${node(kind.whole, locale)}\\frac{${node(kind.num, locale)}}{${node(kind.den, locale)}}"
        is DisplayNodeKindDto.Pow -> "{${node(kind.base, locale)}}^{${node(kind.exp, locale)}}"
        is DisplayNodeKindDto.Root -> root(kind, locale)
        is DisplayNodeKindDto.Delimited -> delimited(kind, locale)
        is DisplayNodeKindDto.Func -> func(kind, locale)
        is DisplayNodeKindDto.Deriv -> deriv(kind, locale)
        is DisplayNodeKindDto.Prime -> node(kind.base, locale) + "'".repeat(kind.order.coerceAtLeast(1))
        is DisplayNodeKindDto.Limit -> limit(kind, locale)
        is DisplayNodeKindDto.Integral -> integral(kind, locale)
        is DisplayNodeKindDto.EvalBar ->
            "\\left.${node(kind.body, locale)}\\right|_{${node(kind.lower, locale)}}^{${node(kind.upper, locale)}}"
        is DisplayNodeKindDto.Sigma ->
            "\\sum_{${kind.variable}=${node(kind.lower, locale)}}^{${node(kind.upper, locale)}} ${node(kind.body, locale)}"
        is DisplayNodeKindDto.Matrix -> matrix(kind, locale)
        is DisplayNodeKindDto.Stack -> stack(kind, locale)
        is DisplayNodeKindDto.IntervalSet -> kind.items.joinToString(" \\cup ") { interval(it, locale) }
        is DisplayNodeKindDto.Binom -> binom(kind, locale)
        is DisplayNodeKindDto.Rel -> "${node(kind.left, locale)} ${relOp(kind.op)} ${node(kind.right, locale)}"
    }

    fun spans(spans: List<TextSpanDto>, locale: LocaleDto = LocaleDto.EN): String = spans.joinToString("") { span ->
        when (span) {
            is TextSpanDto.Text -> escape(span.text)
            is TextSpanDto.Math -> "\$${node(span.display, locale)}\$"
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
        AtomKindDto.SYMBOL -> formatSymbol(kind.text)
        else -> kind.text
    }

    private fun formatSymbol(text: String): String = when {
        text in GREEK_SYMBOLS -> "\\$text"
        text.length >= 2 && text[0] == 'C' && text.drop(1).all { it.isDigit() } -> "C_{${text.drop(1)}}"
        else -> text
    }

    private fun unary(kind: DisplayNodeKindDto.Unary, locale: LocaleDto): String = when (kind.op) {
        UnaryOpDto.NEG -> "-${node(kind.arg, locale)}"
        UnaryOpDto.PLUS_MINUS -> "\\pm ${node(kind.arg, locale)}"
        UnaryOpDto.FACTORIAL -> "${node(kind.arg, locale)}!"
        UnaryOpDto.OVERLINE -> "\\overline{${node(kind.arg, locale)}}"
        UnaryOpDto.PERCENT -> "${node(kind.arg, locale)}\\%"
    }

    private fun mul(factors: List<DisplayNodeDto>, locale: LocaleDto): String = buildString {
        val isCrossProduct = factors.size == 2 &&
            isColumnVector3(factors[0].node) &&
            isColumnVector3(factors[1].node)
        factors.forEachIndexed { idx, factor ->
            if (idx > 0) {
                val prev = factors[idx - 1].node
                val cur = factor.node
                if (isCrossProduct) {
                    append(" \\times ")
                } else if (needsMulDot(prev, cur)) {
                    append(" \\cdot ")
                } else if (prev is DisplayNodeKindDto.Atom && prev.kind == AtomKindDto.NUMBER &&
                    (cur is DisplayNodeKindDto.Atom || cur is DisplayNodeKindDto.Pow)
                ) {
                    // Tight juxtaposition for `2x`, `3x^2`.
                } else {
                    append(' ')
                }
            }
            append(node(factor, locale))
        }
    }

    private fun isColumnVector3(kind: DisplayNodeKindDto): Boolean =
        kind is DisplayNodeKindDto.Matrix &&
            kind.rows.size == 3 &&
            kind.rows.all { it.size == 1 }

    private fun needsMulDot(prev: DisplayNodeKindDto, next: DisplayNodeKindDto): Boolean {
        val nextIsNum = when (next) {
            is DisplayNodeKindDto.Atom -> next.kind == AtomKindDto.NUMBER
            is DisplayNodeKindDto.Pow -> (next.base.node as? DisplayNodeKindDto.Atom)?.kind == AtomKindDto.NUMBER
            is DisplayNodeKindDto.Frac, is DisplayNodeKindDto.Mixed, is DisplayNodeKindDto.Unary,
            is DisplayNodeKindDto.Binom, is DisplayNodeKindDto.Matrix -> true
            else -> false
        }
        return nextIsNum || prev is DisplayNodeKindDto.Frac || prev is DisplayNodeKindDto.Mixed || prev is DisplayNodeKindDto.Matrix
    }

    private fun addTerm(index: Int, term: DisplayNodeDto, locale: LocaleDto): String {
        val negated = (term.node as? DisplayNodeKindDto.Unary)?.takeIf { it.op == UnaryOpDto.NEG }
        if (negated == null) return if (index == 0) node(term, locale) else " + ${node(term, locale)}"
        return if (index == 0) "-${node(negated.arg, locale)}" else " - ${node(negated.arg, locale)}"
    }

    private fun root(kind: DisplayNodeKindDto.Root, locale: LocaleDto): String = kind.degree
        ?.let { "\\sqrt[${node(it, locale)}]{${node(kind.radicand, locale)}}" }
        ?: "\\sqrt{${node(kind.radicand, locale)}}"

    private fun delimited(kind: DisplayNodeKindDto.Delimited, locale: LocaleDto): String =
        if (kind.kind == DelimKindDto.ABS) {
            "\\left|${node(kind.inner, locale)}\\right|"
        } else {
            "\\left(${node(kind.inner, locale)}\\right)"
        }

    private fun func(kind: DisplayNodeKindDto.Func, locale: LocaleDto): String {
        fun arg(index: Int) = node(kind.args[index], locale)
        when (val form = kind.protocolNotation()) {
            is ProtocolNotation.NumberSet -> return form.latex
            is ProtocolNotation.Interval -> return interval(form.item, locale)
            is ProtocolNotation.Infix -> return "${arg(0)} ${form.latex} ${arg(1)}"
            ProtocolNotation.ConditionalSum -> return "\\sum_{${arg(0)}} \\left(${arg(1)}\\right)"
            ProtocolNotation.Evaluation -> return "\\left.${arg(0)}\\right|_{${arg(1)}}"
            is ProtocolNotation.Quantifier -> return "${form.latex} ${arg(0)}\\colon ${arg(1)}"
            ProtocolNotation.Builder -> return "\\left\\{${arg(0)} \\mid ${arg(1)}\\right\\}"
            ProtocolNotation.Cardinality -> return "\\left|${arg(0)}\\right|"
            is ProtocolNotation.Call -> {
                val head = when (form.head) {
                    "" -> ""
                    "min", "max" -> "\\${form.head}"
                    "arg min", "arg max" -> "\\operatorname*{${form.head.replace(" ", "\\,")}}"
                    else -> "\\operatorname{${form.head}}"
                }
                val binder = form.binder?.let { "_{${node(it, locale)}}" }.orEmpty()
                val items = form.args.joinToString(", ") { node(it, locale) }
                return "$head$binder\\left($items\\right)"
            }
            null -> Unit
        }
        val display = if (kind.order == 0) MathNotation.displayFuncHead(kind.name, locale) else null
        val base = kind.base?.let { "_{${node(it, locale)}}" }
            ?: display?.subscript?.let { "_{$it}" }.orEmpty()
        val exp = kind.exp?.let { "^{${node(it, locale)}}" }
            ?: display?.superscript?.let { "^{${it.replace('−', '-')}}" }.orEmpty()
        val order = if (kind.order > 0) "^{(${kind.order})}" else ""
        val args = kind.args.joinToString(", ") { node(it, locale) }
        val headName = display?.base ?: kind.name
        val head = if (headName.length == 1) {
            escape(headName)
        } else {
            "\\operatorname{${escape(headName)}}"
        }
        return "$head$base$exp$order\\left($args\\right)"
    }

    private fun deriv(kind: DisplayNodeKindDto.Deriv, locale: LocaleDto): String {
        val variable = kind.variable ?: "x"
        val order = kind.order.coerceAtLeast(1)
        val head = if (order == 1) {
            "\\frac{d}{d $variable}"
        } else {
            "\\frac{d^{$order}}{d $variable^{$order}}"
        }
        val bodyTex = node(kind.body, locale)
        val wrapped = if (
            kind.body.node is DisplayNodeKindDto.Add ||
            kind.body.node is DisplayNodeKindDto.Rel ||
            kind.body.node is DisplayNodeKindDto.Unary ||
            kind.body.node is DisplayNodeKindDto.Mul
        ) {
            "\\left($bodyTex\\right)"
        } else {
            bodyTex
        }
        return "$head $wrapped"
    }

    private fun limit(kind: DisplayNodeKindDto.Limit, locale: LocaleDto): String {
        val mark = when (kind.dir) {
            LimitDirDto.LEFT -> "^{-}"
            LimitDirDto.RIGHT -> "^{+}"
            LimitDirDto.BOTH -> ""
        }
        val bodyTex = node(kind.body, locale)
        val wrapped = if (kind.body.node is DisplayNodeKindDto.Add || kind.body.node is DisplayNodeKindDto.Rel) {
            "\\left($bodyTex\\right)"
        } else {
            bodyTex
        }
        return "\\lim_{${kind.variable ?: "x"} \\to ${node(kind.point, locale)}$mark} $wrapped"
    }

    private fun integral(kind: DisplayNodeKindDto.Integral, locale: LocaleDto): String {
        val lower = kind.lower?.let { "_{${node(it, locale)}}" }.orEmpty()
        val upper = kind.upper?.let { "^{${node(it, locale)}}" }.orEmpty()
        val differential = kind.variable?.let { "\\,d$it" }.orEmpty()
        val bodyTex = node(kind.body, locale)
        val wrapped = if (kind.body.node is DisplayNodeKindDto.Add || kind.body.node is DisplayNodeKindDto.Rel) {
            "\\left($bodyTex\\right)"
        } else {
            bodyTex
        }
        return "\\int$lower$upper $wrapped$differential"
    }

    private fun matrix(kind: DisplayNodeKindDto.Matrix, locale: LocaleDto): String {
        val body = kind.rows.joinToString(" \\\\ ") { row -> row.joinToString(" & ") { node(it, locale) } }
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

    private fun stack(kind: DisplayNodeKindDto.Stack, locale: LocaleDto): String {
        val body = kind.rows.joinToString(" \\\\ ") { node(it, locale) }
        return when (kind.delim) {
            StackDelimDto.BRACE -> "\\begin{cases}$body\\end{cases}"
            StackDelimDto.BRACKET -> "\\left[\\begin{array}{l}$body\\end{array}\\right]"
            StackDelimDto.NONE -> "\\begin{matrix}$body\\end{matrix}"
        }
    }

    private fun interval(item: IntervalItemDto, locale: LocaleDto): String =
        "${lowerEndpoint(item.lower, locale)}, ${upperEndpoint(item.upper, locale)}"

    private fun lowerEndpoint(endpoint: EndpointDto, locale: LocaleDto): String = when (endpoint) {
        is EndpointDto.Finite -> "${if (endpoint.inclusive) "[" else "("}${node(endpoint.value, locale)}"
        EndpointDto.NegInf -> "(-\\infty"
        EndpointDto.PosInf -> "(+\\infty"
    }

    private fun upperEndpoint(endpoint: EndpointDto, locale: LocaleDto): String = when (endpoint) {
        is EndpointDto.Finite -> "${node(endpoint.value, locale)}${if (endpoint.inclusive) "]" else ")"}"
        EndpointDto.NegInf -> "-\\infty)"
        EndpointDto.PosInf -> "+\\infty)"
    }

    private fun binom(kind: DisplayNodeKindDto.Binom, locale: LocaleDto): String = when (kind.kind) {
        BinomKindDto.CHOOSE -> "\\binom{${node(kind.n, locale)}}{${node(kind.r, locale)}}"
        BinomKindDto.PERM -> "P(${node(kind.n, locale)},${node(kind.r, locale)})"
    }

    private fun relOp(op: RelOpDto): String = when (op) {
        RelOpDto.EQ -> "="
        RelOpDto.NEQ -> "\\neq"
        RelOpDto.LT -> "<"
        RelOpDto.LE -> "\\le"
        RelOpDto.GT -> ">"
        RelOpDto.GE -> "\\ge"
    }

    private val GREEK_SYMBOLS = setOf(
        "alpha", "beta", "gamma", "delta", "epsilon", "theta",
        "lambda", "mu", "sigma", "omega", "phi", "psi", "rho", "tau",
    )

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
