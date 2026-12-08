package org.rustmath.editor.io

import org.rustmath.editor.analysis.HeadGroup
import org.rustmath.editor.analysis.OdeScopeResolver
import org.rustmath.editor.analysis.RowAnalyzer
import org.rustmath.editor.model.LimitDirection
import org.rustmath.editor.model.MathNode
import org.rustmath.editor.model.RowNode
import org.rustmath.editor.model.TokenKind

/**
 * Serializes prefix-head groups (`FuncHead`, `DerivHead`, `LimitHead`, `SigmaHead`),
 * postfix modifiers (`Sup`, `Sub`, `!`, `°`, `′`, `″`), and ODE/IVP parenthesized calls
 * (`y′(0)` -> `eval_expr`, `y(0)` in ODE `SystemNode` -> `function`).
 */
internal object ProtocolHeadSerializer {
    internal data class WireItem(
        val wire: String,
        val isOperator: Boolean = false,
        val isNumber: Boolean = false,
        val isSingleLetterVar: Boolean = false,
        val isConstant: Boolean = false,
        val isParenGroup: Boolean = false,
        val isPower: Boolean = false,
        val isAtomicForPower: Boolean = true,
        val explicitMulBefore: Boolean = false,
        val primeBase: String? = null,
        val primeOrder: Int = 0,
    )

    fun pushClosedParenGroup(
        parentItems: MutableList<WireItem>,
        innerWire: String,
        odeFuncs: Set<String>,
    ) {
        val prev = parentItems.lastOrNull()
        // ODE initial condition `y′(0)` or `y″(0)` -> `eval_expr({y},{1|2},{0})` (single-letter ODE var).
        if (prev != null && prev.primeBase != null && prev.primeOrder in 1..2 &&
            OdeScopeResolver.isSingleLetterIdent(prev.primeBase)
        ) {
            parentItems.removeAt(parentItems.lastIndex)
            parentItems.add(
                WireItem(
                    wire = "eval_expr({${prev.primeBase}},{${prev.primeOrder}},{$innerWire})",
                    isAtomicForPower = false,
                ),
            )
            return
        }
        // ODE IVP `y(0)` inside a SystemNode where `y` is differentiated -> `function({y},{0})`.
        if (prev != null && prev.isSingleLetterVar && prev.wire in odeFuncs) {
            parentItems.removeAt(parentItems.lastIndex)
            parentItems.add(
                WireItem(
                    wire = "function({${prev.wire}},{$innerWire})",
                    isAtomicForPower = false,
                ),
            )
            return
        }
        parentItems.add(WireItem(wire = "($innerWire)", isParenGroup = true, isAtomicForPower = true))
    }

    fun serializeHeadGroup(
        row: RowNode,
        group: HeadGroup,
        boundVars: Set<String>,
        odeFuncs: Set<String>,
    ): WireItem {
        val head = row.children[group.headIdx]
        val innerBound = if (group.boundVarName != null) boundVars + group.boundVarName else boundVars
        val argWire = if (group.hasArg) {
            ProtocolSerializer.serializeRow(
                RowNode(row.children.subList(group.argStart, group.argEnd).toList()),
                innerBound,
                odeFuncs,
            )
        } else {
            ""
        }

        return when (head) {
            is MathNode.FuncHead -> serializeFuncHead(row, head, group, argWire, boundVars, odeFuncs)
            is MathNode.DerivHead -> {
                val varWire = ProtocolSerializer.serializeRow(head.variable, boundVars, odeFuncs, inBoundVarSlot = true)
                val w = if (head.order == null) {
                    "derivation_diff({$varWire},{$argWire})"
                } else {
                    val ordWire = ProtocolSerializer.serializeRow(head.order, boundVars, odeFuncs)
                    "nderivation_diff({$varWire},{$ordWire},{$argWire})"
                }
                WireItem(wire = w, isAtomicForPower = false)
            }

            is MathNode.LimitHead -> {
                val varWire = ProtocolSerializer.serializeRow(head.variable, boundVars, odeFuncs, inBoundVarSlot = true)
                val tgtWire = ProtocolSerializer.serializeRow(head.target, boundVars, odeFuncs)
                val kw = when (head.direction) {
                    LimitDirection.BOTH -> "lim"
                    LimitDirection.LEFT -> "lim_left"
                    LimitDirection.RIGHT -> "lim_right"
                }
                WireItem(wire = "$kw({$varWire},{$tgtWire},{$argWire})", isAtomicForPower = false)
            }

            is MathNode.SigmaHead -> {
                val varWire = ProtocolSerializer.serializeRow(head.variable, boundVars, odeFuncs, inBoundVarSlot = true)
                val lowWire = ProtocolSerializer.serializeRow(head.lower, boundVars, odeFuncs)
                val upWire = ProtocolSerializer.serializeRow(head.upper, boundVars, odeFuncs)
                WireItem(wire = "sigma_def({$varWire},{$lowWire},{$upWire},{$argWire})", isAtomicForPower = false)
            }

            else -> error("Unexpected prefix head node: $head")
        }
    }

    fun foldSup(
        items: MutableList<WireItem>,
        sup: MathNode.Sup,
        boundVars: Set<String>,
        odeFuncs: Set<String>,
    ) {
        val expInner = ProtocolSerializer.serializeRow(sup.exp, boundVars, odeFuncs)
        val expStr = if (needsExpParens(sup.exp)) "($expInner)" else expInner
        val prev = items.removeLastOrNull()
        if (prev == null || prev.isOperator) {
            if (prev != null) items.add(prev)
            items.add(WireItem(wire = "^$expStr", isPower = true, isAtomicForPower = false))
            return
        }
        val baseStr = if (prev.isAtomicForPower) prev.wire else "(${prev.wire})"
        items.add(
            WireItem(
                wire = "$baseStr^$expStr",
                isPower = true,
                isAtomicForPower = false,
                explicitMulBefore = prev.explicitMulBefore,
            ),
        )
    }

    fun foldSub(
        items: MutableList<WireItem>,
        sub: MathNode.Sub,
        boundVars: Set<String>,
        odeFuncs: Set<String>,
    ) {
        val subStr = ProtocolSerializer.serializeRow(sub.sub, boundVars, odeFuncs)
        val prev = items.removeLastOrNull()
        if (prev == null || prev.isOperator) {
            if (prev != null) items.add(prev)
            items.add(WireItem(wire = "_$subStr", isAtomicForPower = true))
            return
        }
        items.add(WireItem(wire = "${prev.wire}_$subStr", isAtomicForPower = true))
    }

    fun foldPostfixToken(items: MutableList<WireItem>, symbol: String) {
        val prev = items.removeLastOrNull()
        if (prev == null || prev.isOperator) {
            if (prev != null) items.add(prev)
            items.add(WireItem(wire = symbol, isAtomicForPower = false))
            return
        }
        val wrapped = when (symbol) {
            "!" -> WireItem(wire = "factorial({${prev.wire}})", isAtomicForPower = false, explicitMulBefore = true)
            "°" -> WireItem(wire = "deg({${prev.wire}})", isAtomicForPower = false, explicitMulBefore = true)
            "′" -> if (prev.primeBase != null && prev.primeOrder == 1) {
                WireItem(
                    wire = "derivation2_prime({${prev.primeBase}})",
                    isAtomicForPower = false,
                    explicitMulBefore = true,
                    primeBase = prev.primeBase,
                    primeOrder = 2,
                )
            } else {
                WireItem(
                    wire = "derivation_prime({${prev.wire}})",
                    isAtomicForPower = false,
                    explicitMulBefore = true,
                    primeBase = prev.wire,
                    primeOrder = 1,
                )
            }

            "″" -> WireItem(
                wire = "derivation2_prime({${prev.wire}})",
                isAtomicForPower = false,
                explicitMulBefore = true,
                primeBase = prev.wire,
                primeOrder = 2,
            )

            else -> WireItem(wire = "${prev.wire}$symbol", isAtomicForPower = false)
        }
        items.add(wrapped)
    }

    private fun serializeFuncHead(
        row: RowNode,
        head: MathNode.FuncHead,
        group: HeadGroup,
        argWire: String,
        boundVars: Set<String>,
        odeFuncs: Set<String>,
    ): WireItem {
        val subRow = if (group.subIdx >= 0) (row.children[group.subIdx] as? MathNode.Sub)?.sub else null
        val supRow = if (group.supIdx >= 0) (row.children[group.supIdx] as? MathNode.Sup)?.exp else null

        if (head.name == "log") {
            val call = if (subRow != null) {
                val baseWire = ProtocolSerializer.serializeRow(subRow, boundVars, odeFuncs)
                "log({$argWire},{$baseWire})"
            } else {
                "log10({$argWire})"
            }
            return applyHeadSupIfPresent(call, supRow, boundVars, odeFuncs)
        }
        // `sin⁻¹(x)` / `cos⁻¹(x)` / `tan⁻¹(x)` / `cot⁻¹(x)` map to inverse trig wire names (`asin`..`acot`).
        if (supRow != null && isNegativeOneRow(supRow)) {
            INV_TRIG_MAP[head.name]?.let { invName ->
                return WireItem(wire = "$invName({$argWire})", isAtomicForPower = false)
            }
        }
        val call = "${head.name}({$argWire})"
        return applyHeadSupIfPresent(call, supRow, boundVars, odeFuncs)
    }

    private fun applyHeadSupIfPresent(
        baseCall: String,
        supRow: RowNode?,
        boundVars: Set<String>,
        odeFuncs: Set<String>,
    ): WireItem {
        if (supRow == null) return WireItem(wire = baseCall, isAtomicForPower = false)
        val expInner = ProtocolSerializer.serializeRow(supRow, boundVars, odeFuncs)
        val expStr = if (needsExpParens(supRow)) "($expInner)" else expInner
        return WireItem(wire = "($baseCall)^$expStr", isPower = true, isAtomicForPower = false)
    }

    private fun isNegativeOneRow(row: RowNode): Boolean {
        val unwrapped = if (RowAnalyzer.analyze(row).isOuterMatchedPair(0, row.size)) {
            RowNode(row.children.subList(1, row.size - 1).toList())
        } else {
            row
        }
        if (unwrapped.size != 2) return false
        val op = unwrapped.children[0] as? MathNode.Token ?: return false
        val d = unwrapped.children[1] as? MathNode.Token ?: return false
        return op.kind == TokenKind.OPERATOR && (op.text == "−" || op.text == "-") &&
            d.kind == TokenKind.DIGIT && d.text == "1"
    }

    private fun needsExpParens(exp: RowNode): Boolean {
        if (exp.isEmpty) return false
        if (exp.size == 1) {
            val only = exp.children[0]
            return only is MathNode.Fraction || only is MathNode.MixedFraction || only is MathNode.Sup
        }
        if (exp.children.all(::isNumericToken)) return false
        if (exp.size == 2 && exp.children[0] is MathNode.Token && exp.children[1] is MathNode.Sub) return false
        return true
    }

    private fun isNumericToken(node: MathNode): Boolean =
        node is MathNode.Token && (node.kind == TokenKind.DIGIT || node.kind == TokenKind.DECIMAL)

    private val INV_TRIG_MAP = mapOf(
        "sin" to "asin",
        "cos" to "acos",
        "tan" to "atan",
        "cot" to "acot",
        "sec" to "asec",
        "csc" to "acsc",
        "sinh" to "asinh",
        "cosh" to "acosh",
        "tanh" to "atanh",
        "coth" to "acoth",
        "sech" to "asech",
        "csch" to "acsch",
    )
}
