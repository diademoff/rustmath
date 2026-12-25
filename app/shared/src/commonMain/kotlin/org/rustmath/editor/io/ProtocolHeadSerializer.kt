package org.rustmath.editor.io

import org.rustmath.editor.analysis.HeadGroup
import org.rustmath.editor.analysis.OdeScopeResolver
import org.rustmath.editor.analysis.RowAnalyzer
import org.rustmath.editor.io.EditorWire.Companion.call
import org.rustmath.editor.io.EditorWire.Companion.leaf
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
        val wire: EditorWire,
        val isOperator: Boolean = false,
        val isNumber: Boolean = false,
        val isSingleLetterVar: Boolean = false,
        val isConstant: Boolean = false,
        val isParenGroup: Boolean = false,
        val isPower: Boolean = false,
        val isAtomicForPower: Boolean = true,
        val explicitMulBefore: Boolean = false,
        val primeBase: EditorWire? = null,
        val primeOrder: Int = 0,
    )

    fun pushClosedParenGroup(
        parentItems: MutableList<WireItem>,
        innerWire: EditorWire,
        odeFuncs: Set<String>,
    ) {
        val prev = parentItems.lastOrNull()
        // ODE initial condition `y′(0)` or `y″(0)` -> `eval_expr({y},{1|2},{0})` (single-letter ODE var).
        if (prev != null && prev.primeBase != null && prev.primeOrder in 1..2 &&
            OdeScopeResolver.isSingleLetterIdent(prev.primeBase.text)
        ) {
            parentItems.removeAt(parentItems.lastIndex)
            parentItems.add(
                WireItem(
                    wire = call("eval_expr", prev.primeBase, leaf("number", prev.primeOrder.toString()), innerWire),
                    isAtomicForPower = false,
                ),
            )
            return
        }
        // ODE IVP `y(0)` inside a SystemNode where `y` is differentiated -> `function({y},{0})`.
        if (prev != null && prev.isSingleLetterVar && prev.wire.text in odeFuncs) {
            parentItems.removeAt(parentItems.lastIndex)
            parentItems.add(
                WireItem(
                    wire = call("function", prev.wire, innerWire),
                    isAtomicForPower = false,
                ),
            )
            return
        }
        parentItems.add(WireItem(call("group", innerWire).spelled("($innerWire)"), isParenGroup = true))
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
            EditorWire.row(emptyList())
        }

        return when (head) {
            is MathNode.FuncHead -> serializeFuncHead(row, head, group, argWire, boundVars, odeFuncs)
            is MathNode.DerivHead -> {
                val varWire = ProtocolSerializer.serializeRow(head.variable, boundVars, odeFuncs, inBoundVarSlot = true)
                val w = if (head.order == null) {
                    call("derivation_diff", varWire, argWire)
                } else {
                    val ordWire = ProtocolSerializer.serializeRow(head.order, boundVars, odeFuncs)
                    call("nderivation_diff", varWire, ordWire, argWire)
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
                WireItem(call(kw, varWire, tgtWire, argWire), isAtomicForPower = false)
            }

            is MathNode.SigmaHead -> {
                val varWire = ProtocolSerializer.serializeRow(head.variable, boundVars, odeFuncs, inBoundVarSlot = true)
                val lowWire = ProtocolSerializer.serializeRow(head.lower, boundVars, odeFuncs)
                val upWire = ProtocolSerializer.serializeRow(head.upper, boundVars, odeFuncs)
                WireItem(call("sigma_def", varWire, lowWire, upWire, argWire), isAtomicForPower = false)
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
            items.add(WireItem(leaf("sign", "^$expStr"), isPower = true, isAtomicForPower = false))
            return
        }
        val baseStr = if (prev.isAtomicForPower) prev.wire else "(${prev.wire})"
        items.add(
            WireItem(
                wire = call("pow", prev.wire, expInner).spelled("$baseStr^$expStr"),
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
            items.add(WireItem(leaf("sign", "_$subStr")))
            return
        }
        val simple = "symbol" in prev.wire.ast && ("symbol" in subStr.ast || "number" in subStr.ast)
        items.add(WireItem(leaf(if (simple) "symbol" else "invalid", "${prev.wire}_$subStr")))
    }

    fun foldPostfixToken(items: MutableList<WireItem>, symbol: String) {
        val prev = items.removeLastOrNull()
        if (prev == null || prev.isOperator) {
            if (prev != null) items.add(prev)
            items.add(WireItem(leaf("sign", symbol), isAtomicForPower = false))
            return
        }
        val wrapped = when (symbol) {
            "!", "%", "°" -> {
                val name = when (symbol) { "!" -> "factorial"; "%" -> "percent"; else -> "deg" }
                WireItem(call(name, prev.wire), isAtomicForPower = false, explicitMulBefore = true)
            }
            "′" -> if (prev.primeBase != null && prev.primeOrder == 1) {
                WireItem(
                    wire = call("derivation2_prime", prev.primeBase),
                    isAtomicForPower = false,
                    explicitMulBefore = true,
                    primeBase = prev.primeBase,
                    primeOrder = 2,
                )
            } else {
                WireItem(
                    wire = call("derivation_prime", prev.wire),
                    isAtomicForPower = false,
                    explicitMulBefore = true,
                    primeBase = prev.wire,
                    primeOrder = 1,
                )
            }

            "″" -> WireItem(
                wire = call("derivation2_prime", prev.wire),
                isAtomicForPower = false,
                explicitMulBefore = true,
                primeBase = prev.wire,
                primeOrder = 2,
            )

            else -> WireItem(leaf("invalid", "${prev.wire}$symbol"), isAtomicForPower = false)
        }
        items.add(wrapped)
    }

    private fun serializeFuncHead(
        row: RowNode,
        head: MathNode.FuncHead,
        group: HeadGroup,
        argWire: EditorWire,
        boundVars: Set<String>,
        odeFuncs: Set<String>,
    ): WireItem {
        val subRow = if (group.subIdx >= 0) (row.children[group.subIdx] as? MathNode.Sub)?.sub else null
        val supRow = if (group.supIdx >= 0) (row.children[group.supIdx] as? MathNode.Sup)?.exp else null

        if (head.name == "log") {
            val call = if (subRow != null) {
                val baseWire = ProtocolSerializer.serializeRow(subRow, boundVars, odeFuncs)
                call("log", argWire, baseWire)
            } else {
                call("log10", argWire)
            }
            return applyHeadSupIfPresent(call, supRow, boundVars, odeFuncs)
        }
        // `sin⁻¹(x)` / `cos⁻¹(x)` / `tan⁻¹(x)` / `cot⁻¹(x)` map to inverse trig wire names (`asin`..`acot`).
        if (supRow != null && isNegativeOneRow(supRow)) {
            INV_TRIG_MAP[head.name]?.let { invName ->
                return WireItem(call(invName, argWire), isAtomicForPower = false)
            }
        }
        if (head.name in AstCallBuilders.MULTI_ARG_FUNCS && group.hasArg) {
            val argSlice = row.children.subList(group.argStart, group.argEnd)
            val argParts = splitTopLevelCommas(argSlice).map { part ->
                ProtocolSerializer.serializeRow(RowNode(part), boundVars, odeFuncs)
            }
            val call = if (head.name in setOf("eval_at", "compare_real", "union_ineq", "poly_deg", "poly_rem", "chain_eq", "set_eq")) {
                call("function", leaf("symbol", head.name), *argParts.toTypedArray())
            } else call(head.name, *argParts.toTypedArray())
            return applyHeadSupIfPresent(call, supRow, boundVars, odeFuncs)
        }
        val call = if (head.name in AstCallBuilders.FUNCTION_SYMBOLS) {
            call("function", leaf("symbol", head.name), argWire)
        } else call(head.name, argWire)
        return applyHeadSupIfPresent(call, supRow, boundVars, odeFuncs)
    }

    private fun splitTopLevelCommas(nodes: List<MathNode>): List<List<MathNode>> {
        val parts = mutableListOf<List<MathNode>>()
        var start = 0
        var depth = 0
        for ((i, n) in nodes.withIndex()) {
            when {
                n is MathNode.Token && n.kind == TokenKind.LPAREN -> depth++
                n is MathNode.Token && n.kind == TokenKind.RPAREN -> if (depth > 0) depth--
                n is MathNode.Token && n.kind == TokenKind.COMMA && depth == 0 -> {
                    parts.add(nodes.subList(start, i).toList())
                    start = i + 1
                }
            }
        }
        parts.add(nodes.subList(start, nodes.size).toList())
        return parts
    }

    private fun applyHeadSupIfPresent(
        baseCall: EditorWire,
        supRow: RowNode?,
        boundVars: Set<String>,
        odeFuncs: Set<String>,
    ): WireItem {
        if (supRow == null) return WireItem(wire = baseCall, isAtomicForPower = false)
        val expInner = ProtocolSerializer.serializeRow(supRow, boundVars, odeFuncs)
        val expStr = if (needsExpParens(supRow)) "($expInner)" else expInner
        return WireItem(call("pow", baseCall, expInner).spelled("($baseCall)^$expStr"), isPower = true, isAtomicForPower = false)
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
