package org.rustmath.ui.math

import org.rustmath.model.AtomKindDto
import org.rustmath.model.DelimKindDto
import org.rustmath.model.DisplayNodeDto
import org.rustmath.model.DisplayNodeKindDto
import org.rustmath.model.DisplayNodeKindDto.Func
import org.rustmath.model.EndpointDto
import org.rustmath.model.IntervalItemDto
import org.rustmath.model.RelOpDto

/** Both renderers must agree on which protocol wrappers can be removed without losing arguments. */
internal sealed interface ProtocolNotation {
    data class SetSymbol(val glyph: String, val latex: String, val subscript: String? = null) : ProtocolNotation
    data class Interval(val item: IntervalItemDto) : ProtocolNotation
    data class Infix(val glyph: String, val latex: String, val left: DisplayNodeDto, val right: DisplayNodeDto) : ProtocolNotation
    data class Call(val head: String, val args: List<DisplayNodeDto>, val binder: DisplayNodeDto? = null) : ProtocolNotation
    data class Quantifier(val glyph: String, val latex: String) : ProtocolNotation
    data object ConditionalSum : ProtocolNotation
    data object Evaluation : ProtocolNotation
    data class Braces(val separator: String, val latex: String) : ProtocolNotation
    data object Cardinality : ProtocolNotation
}

private val Func.plain get() = order == 0 && base == null && exp == null

private fun Func.setSymbol(): ProtocolNotation.SetSymbol? {
    if (!plain || args.singleOrNull()?.node != DisplayNodeKindDto.Atom(AtomKindDto.NUMBER, "0")) return null
    return when (name) {
        "set_N" -> ProtocolNotation.SetSymbol("ℕ", "\\mathbb{N}")
        "set_Z" -> ProtocolNotation.SetSymbol("ℤ", "\\mathbb{Z}")
        "set_R" -> ProtocolNotation.SetSymbol("ℝ", "\\mathbb{R}")
        "set_R2" -> ProtocolNotation.SetSymbol("ℝ²", "\\mathbb{R}^{2}")
        "set_Q" -> ProtocolNotation.SetSymbol("ℚ", "\\mathbb{Q}")
        "set_Z2" -> ProtocolNotation.SetSymbol("ℤ²", "\\mathbb{Z}^{2}")
        "set_Z0" -> ProtocolNotation.SetSymbol("ℤ", "\\mathbb{Z}_{\\ge 0}", "≥0")
        "set_empty" -> ProtocolNotation.SetSymbol("∅", "\\varnothing")
        else -> null
    }
}

private val intervalNames = setOf("interval_oo", "interval_oc", "interval_co", "interval_cc")
private val setOperations = setOf("set_union", "set_inter", "set_diff")
private val logicOperations = setOf("implies_rel", "iff_rel", "and_rel", "or_rel")
private val quantifiers = setOf("forall_rel", "exists_rel", "exists_uniq_rel", "nexists_rel")

private fun Func.interval(): ProtocolNotation.Interval? {
    if (args.size != 2) return null
    val upper = args[1].node
    val infinity = upper is DisplayNodeKindDto.Atom && upper.kind == AtomKindDto.CONST &&
        (upper.text == "inf" || upper.text == "∞")
    val item = IntervalItemDto(
        lower = EndpointDto.Finite(args[0], name.startsWith("interval_c")),
        upper = if (infinity && name.endsWith('o')) EndpointDto.PosInf else EndpointDto.Finite(args[1], name.endsWith('c')),
    )
    return ProtocolNotation.Interval(item)
}

private fun Func.isSet() = plain && (setSymbol() != null || isBuilder() ||
    (name == "set_list" && args.isNotEmpty()) ||
    (args.size == 2 && (name in intervalNames || name in setOperations)))

private fun Func.hasSetDomain() = plain && args.size == 2 && (args[1].node as? Func)?.isSet() == true

private fun Func.isMembership() = name == "set_in" && hasSetDomain()

private fun Func.isBuilder() = plain && name == "set_builder" && args.size == 2

private fun DisplayNodeKindDto.isSystem() = this is DisplayNodeKindDto.Stack && rows.isNotEmpty()

private fun DisplayNodeKindDto.usesOnly(symbol: DisplayNodeKindDto): Boolean {
    fun matches(arg: DisplayNodeDto?) = arg == null || arg.node.usesOnly(symbol)
    return when (this) {
        is DisplayNodeKindDto.Atom -> kind != AtomKindDto.SYMBOL || this == symbol
        is DisplayNodeKindDto.Sub -> this == symbol
        is DisplayNodeKindDto.Unary -> matches(arg)
        is DisplayNodeKindDto.Delimited -> matches(inner)
        is DisplayNodeKindDto.Add -> terms.all(::matches)
        is DisplayNodeKindDto.Mul -> factors.all(::matches)
        is DisplayNodeKindDto.Frac -> matches(num) && matches(den)
        is DisplayNodeKindDto.Mixed -> matches(whole) && matches(num) && matches(den)
        is DisplayNodeKindDto.Pow -> matches(base) && matches(exp)
        is DisplayNodeKindDto.Root -> matches(degree) && matches(radicand)
        is Func -> name != "set_builder" && matches(base) && matches(exp) && args.all(::matches)
        else -> false
    }
}

private fun DisplayNodeKindDto.isExtremumDomain(objective: DisplayNodeKindDto): Boolean = when (this) {
    is DisplayNodeKindDto.Atom -> kind == AtomKindDto.SYMBOL && objective.usesOnly(this)
    is DisplayNodeKindDto.Sub -> objective.usesOnly(this)
    is DisplayNodeKindDto.Rel -> op != RelOpDto.NEQ
    is Func -> isMembership()
    else -> isSystem()
}

private fun Func.extremum(): ProtocolNotation.Call? {
    val domain = args.firstOrNull()?.node ?: return null
    val head = when (name) {
        "opt_argmin" -> "arg min"
        "opt_argmax" -> "arg max"
        else -> name.removePrefix("opt_")
    }
    if (args.size == 2 && domain.isExtremumDomain(args[1].node)) {
        return ProtocolNotation.Call(head, listOf(args[1]), args[0])
    }
    if (args.size != 1 || name.startsWith("opt_arg") || domain !is Func) return null
    return when {
        domain.isBuilder() -> ProtocolNotation.Call(head, args)
        domain.plain && domain.name == "set_list" && domain.args.isNotEmpty() -> ProtocolNotation.Call(head, domain.args)
        else -> null
    }
}

private fun DisplayNodeKindDto.isBinder(): Boolean = when (this) {
    is DisplayNodeKindDto.Atom -> kind == AtomKindDto.SYMBOL
    is DisplayNodeKindDto.Sub, is DisplayNodeKindDto.Rel, is DisplayNodeKindDto.Stack -> true
    is Func -> isMembership() || (plain && name == "tuple_expr" && args.size >= 2)
    else -> false
}

private fun Func.binary(glyph: String, latex: String): ProtocolNotation.Infix? {
    if (args.size != 2) return null
    fun operand(index: Int): DisplayNodeDto {
        val arg = args[index]
        val inner = arg.node as? Func ?: return arg
        if (!inner.plain || inner.args.size != 2) return arg
        val grouped = when (name) {
            in setOperations -> inner.name in setOperations &&
                (inner.name != name || name == "set_diff" && index == 1)
            in logicOperations -> inner.name in quantifiers || inner.name in logicOperations &&
                (inner.name != name || name == "implies_rel" || name == "iff_rel")
            else -> false
        }
        return if (grouped) DisplayNodeDto(DisplayNodeKindDto.Delimited(DelimKindDto.PAREN, arg)) else arg
    }
    return ProtocolNotation.Infix(glyph, latex, operand(0), operand(1))
}

internal fun Func.protocolNotation(): ProtocolNotation? {
    if (!plain) return null
    return when (name) {
        in intervalNames -> interval()
        "set_in" -> if (isMembership()) binary("∈", "\\in") else null
        "set_notin" -> if (hasSetDomain()) binary("∉", "\\notin") else null
        "set_diff" -> binary("∖", "\\setminus")
        "set_inter" -> binary("∩", "\\cap")
        "set_union" -> binary("∪", "\\cup")
        "set_subset" -> binary("⊆", "\\subseteq")
        "set_supset" -> binary("⊇", "\\supseteq")
        "implies_rel" -> binary("⇒", "\\Rightarrow")
        "iff_rel" -> binary("⇔", "\\Leftrightarrow")
        "and_rel" -> binary("∧", "\\land")
        "or_rel" -> binary("∨", "\\lor")
        "not_rel" -> if (args.size == 1) ProtocolNotation.Call("¬", args) else null
        "not_divides" -> binary("∤", "\\nmid")
        "compare", "compare_real" -> binary("?", "\\mathrel{?}")
        "sum_cond" -> ProtocolNotation.ConditionalSum.takeIf { args.size == 2 && args[0].node.isSystem() }
        "set_builder" -> if (isBuilder()) ProtocolNotation.Braces(" ∣ ", " \\mid ") else null
        "set_list" -> if (args.isNotEmpty()) ProtocolNotation.Braces(", ", ", ") else null
        "card_set" -> ProtocolNotation.Cardinality.takeIf { (args.singleOrNull()?.node as? Func)?.isSet() == true }
        "tuple_expr" -> if (args.size >= 2) ProtocolNotation.Call("", args) else null
        "eval_where" -> ProtocolNotation.Evaluation.takeIf { args.size == 2 }
        "opt_min", "opt_max", "opt_argmin", "opt_argmax" -> extremum()
        "area_of" -> if ((args.singleOrNull()?.node as? Func)?.isBuilder() == true) ProtocolNotation.Call("Area", args) else null
        in quantifiers -> {
            if (args.size != 2 || !args[0].node.isBinder()) return null
            when (name) {
                "forall_rel" -> ProtocolNotation.Quantifier("∀", "\\forall")
                "exists_rel" -> ProtocolNotation.Quantifier("∃", "\\exists")
                "exists_uniq_rel" -> ProtocolNotation.Quantifier("∃!", "\\exists!")
                else -> ProtocolNotation.Quantifier("∄", "\\nexists")
            }
        }
        else -> setSymbol()
    }
}
