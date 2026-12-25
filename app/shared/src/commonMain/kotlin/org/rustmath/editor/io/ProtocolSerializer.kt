package org.rustmath.editor.io

import org.rustmath.editor.analysis.OdeScopeResolver
import org.rustmath.editor.analysis.RowAnalyzer
import org.rustmath.editor.analysis.RowSegment
import org.rustmath.editor.io.ProtocolHeadSerializer.WireItem
import org.rustmath.editor.io.EditorWire.Companion.call
import org.rustmath.editor.io.EditorWire.Companion.leaf
import org.rustmath.editor.model.BinomKind
import org.rustmath.editor.model.IncompleteReason
import org.rustmath.editor.model.InputValidation
import org.rustmath.editor.model.MathNode
import org.rustmath.editor.model.RowNode
import org.rustmath.editor.model.SlotPath
import org.rustmath.editor.model.TokenKind
import org.rustmath.editor.model.isLParen
import org.rustmath.editor.model.isRParen

/**
 * Deterministic serializer and validator from AST v2 + prefix heads to `math-core` protocol wire syntax,
 * driven by [RowAnalyzer], [ProtocolHeadSerializer], and [OdeScopeResolver].
 */
object ProtocolSerializer {
    fun validate(root: RowNode): InputValidation {
        if (root.isEmpty) return InputValidation.Empty
        findFirstIncomplete(root, SlotPath())?.let { return it }
        val wire = serializeRow(root)
        // serde_json permits fewer than 128 nested containers, including request and envelope.
        if (wire.jsonDepth + 2 >= 128) return InputValidation.Incomplete(reason = IncompleteReason.TOO_DEEP)
        return InputValidation.Ready("{$wire}", wire.envelope())
    }

    fun serialize(root: RowNode): String {
        if (root.isEmpty) return ""
        return "{${serializeRow(root)}}"
    }

    internal fun serializeRow(
        row: RowNode,
        boundVars: Set<String> = emptySet(),
        odeFuncs: Set<String> = emptySet(),
        inBoundVarSlot: Boolean = false,
    ): EditorWire {
        val analysis = RowAnalyzer.analyze(row)
        val parts = mutableListOf<EditorWire>()
        for ((segIdx, seg) in analysis.segments.withIndex()) {
            if (segIdx > 0) {
                val sepIdx = analysis.segments[segIdx - 1].end
                if (sepIdx < row.size) {
                    val sepNode = row.children[sepIdx]
                    if (sepNode is MathNode.Token) parts.add(leaf("sign", serializeToken(sepNode, boundVars, inBoundVarSlot)))
                }
            }
            if (!seg.isEmpty) {
                parts.add(serializeSegment(row, seg, boundVars, odeFuncs, inBoundVarSlot))
            }
        }
        return EditorWire.row(parts)
    }

    private fun serializeSegment(
        row: RowNode,
        seg: RowSegment,
        boundVars: Set<String>,
        odeFuncs: Set<String>,
        inBoundVarSlot: Boolean,
    ): EditorWire {
        val analysis = RowAnalyzer.analyze(row)
        val ghostOpenCount = analysis.ghostOpensAt[seg.start]?.size ?: 0
        val stack = ArrayDeque<MutableList<WireItem>>()
        stack.addLast(mutableListOf())
        repeat(ghostOpenCount) { stack.addLast(mutableListOf()) }

        var i = seg.start
        while (i < seg.end) {
            val headGroup = analysis.headGroupByHead[i]
            if (headGroup != null) {
                stack.last().add(ProtocolHeadSerializer.serializeHeadGroup(row, headGroup, boundVars, odeFuncs))
                i = headGroup.fullEnd
                continue
            }
            val node = row.children[i]
            when {
                node.isLParen() -> {
                    stack.addLast(mutableListOf())
                    i++
                }

                node.isRParen() -> {
                    if (stack.size > 1) {
                        val inner = joinItems(stack.removeLast())
                        ProtocolHeadSerializer.pushClosedParenGroup(stack.last(), inner, odeFuncs)
                    }
                    i++
                }

                isNumericToken(node) -> {
                    val numSb = StringBuilder()
                    while (i < seg.end && isNumericToken(row.children[i])) {
                        numSb.append((row.children[i] as MathNode.Token).text)
                        i++
                    }
                    stack.last().add(WireItem(leaf("number", numSb.toString()), isNumber = true))
                }

                node is MathNode.Sup -> {
                    ProtocolHeadSerializer.foldSup(stack.last(), node, boundVars, odeFuncs)
                    i++
                }

                node is MathNode.Sub -> {
                    ProtocolHeadSerializer.foldSub(stack.last(), node, boundVars, odeFuncs)
                    i++
                }

                node is MathNode.Token && node.kind == TokenKind.POSTFIX -> {
                    ProtocolHeadSerializer.foldPostfixToken(stack.last(), node.text)
                    i++
                }

                else -> {
                    stack.last().add(nodeToWireItem(node, boundVars, odeFuncs, inBoundVarSlot))
                    i++
                }
            }
        }

        while (stack.size > 1) {
            val inner = joinItems(stack.removeLast())
            ProtocolHeadSerializer.pushClosedParenGroup(stack.last(), inner, odeFuncs)
        }
        return joinItems(stack.last())
    }

    private fun nodeToWireItem(
        node: MathNode,
        boundVars: Set<String>,
        odeFuncs: Set<String>,
        inBoundVarSlot: Boolean,
    ): WireItem = when (node) {
        is MathNode.Token -> {
            val isConst = OdeScopeResolver.isContextConstant(node, boundVars, inBoundVarSlot)
            val w = serializeToken(node, boundVars, inBoundVarSlot)
            WireItem(
                wire = leaf(when {
                    isConst -> "constant"
                    node.kind == TokenKind.VARIABLE || node.kind == TokenKind.CONSTANT -> "symbol"
                    else -> "sign"
                }, w),
                isOperator = node.kind == TokenKind.OPERATOR,
                isSingleLetterVar = !isConst && node.kind == TokenKind.VARIABLE && node.text.length == 1,
                isConstant = isConst,
                isAtomicForPower = node.kind != TokenKind.OPERATOR,
            )
        }

        is MathNode.Fraction -> WireItem(
            wire = call("frac", serializeRow(node.num, boundVars, odeFuncs), serializeRow(node.den, boundVars, odeFuncs)),
            isAtomicForPower = false,
        )

        is MathNode.MixedFraction -> WireItem(
            wire = call("mfrac", serializeRow(node.whole, boundVars, odeFuncs),
                serializeRow(node.num, boundVars, odeFuncs), serializeRow(node.den, boundVars, odeFuncs)),
            isAtomicForPower = false,
        )

        is MathNode.Root -> {
            val w = if (node.degree == null) {
                call("root2", serializeRow(node.radicand, boundVars, odeFuncs))
            } else {
                call("root", serializeRow(node.degree, boundVars, odeFuncs), serializeRow(node.radicand, boundVars, odeFuncs))
            }
            WireItem(wire = w, isAtomicForPower = false)
        }

        is MathNode.Abs -> WireItem(call("abs", serializeRow(node.inner, boundVars, odeFuncs)), isAtomicForPower = false)
        is MathNode.Binom -> {
            val fn = if (node.kind == BinomKind.CHOOSE) "choose" else "permutation"
            WireItem(
                wire = call(fn, serializeRow(node.n, boundVars, odeFuncs), serializeRow(node.k, boundVars, odeFuncs)),
                isAtomicForPower = false,
            )
        }

        is MathNode.MatrixNode -> {
            val rowsWire = node.rows.map { r ->
                call("mat_row", *r.map { cell -> serializeRow(cell, boundVars, odeFuncs) }.toTypedArray())
            }
            WireItem(call("mat", *rowsWire.toTypedArray()), isAtomicForPower = false)
        }

        is MathNode.SystemNode -> {
            val sysOdeFuncs = OdeScopeResolver.collectOdeDependentVars(node)
            val eqs = node.rows.map { r -> serializeSystemEquation(r, boundVars, sysOdeFuncs) }
            val w = if (node.isUnion) call("function", leaf("symbol", "union_ineq"), *eqs.toTypedArray()) else call("system", *eqs.toTypedArray())
            WireItem(w, isAtomicForPower = false)
        }

        is MathNode.IntegralNode -> {
            val varName = OdeScopeResolver.boundVarNameFor(node)
            val bodyBound = if (varName != null) boundVars + varName else boundVars
            val varWire = serializeRow(node.variable, boundVars, odeFuncs, inBoundVarSlot = true)
            val bodyWire = serializeRow(node.body, bodyBound, odeFuncs)
            val w = if (node.isDefinite) {
                val lowWire = serializeRow(node.lower!!, boundVars, odeFuncs)
                val upWire = serializeRow(node.upper!!, boundVars, odeFuncs)
                call("integral_def", lowWire, upWire, bodyWire, varWire)
            } else {
                call("integral", bodyWire, varWire)
            }
            WireItem(wire = w, isAtomicForPower = false)
        }

        else -> WireItem(EditorWire.row(emptyList()), isAtomicForPower = false)
    }

    private fun joinItems(items: List<WireItem>): EditorWire {
        val parts = mutableListOf<EditorWire>()
        for ((idx, item) in items.withIndex()) {
            if (idx > 0) {
                val sep = multiplicationSeparator(items[idx - 1], item)
                if (sep == "*") parts.add(leaf("sign", "*"))
                if (sep == " ") {
                    parts.add(item.wire.spelled(" ${item.wire}"))
                    continue
                }
            }
            parts.add(item.wire)
        }
        return EditorWire.row(parts)
    }

    private fun multiplicationSeparator(prev: WireItem, next: WireItem): String {
        if (prev.isOperator || next.isOperator) return ""
        if (prev.wire.text == "_" || next.wire.text == "_") return ""
        if (next.explicitMulBefore) return "*"
        if (next.wire.text.startsWith("(") && endsWithIdentifierToken(prev.wire.text)) return "*"
        if (prev.isNumber) {
            if (next.isSingleLetterVar || next.isConstant || next.isParenGroup) return ""
            if (next.isPower && next.wire.text.firstOrNull()?.isLetter() == true) return ""
        }
        if (prev.isParenGroup && next.isParenGroup) return ""
        return " "
    }

    private fun serializeSystemEquation(row: RowNode, boundVars: Set<String>, odeFuncs: Set<String>): EditorWire {
        val relIdx = findTopLevelRelationIndex(row.children)
        if (relIdx in 1 until row.children.lastIndex) {
            val op = serializeToken(row.children[relIdx] as MathNode.Token, boundVars, inBoundVarSlot = false)
            val lhs = serializeRow(RowNode(row.children.subList(0, relIdx).toList()), boundVars, odeFuncs)
            val rhs = serializeRow(RowNode(row.children.subList(relIdx + 1, row.children.size).toList()), boundVars, odeFuncs)
            return EditorWire.row(listOf(lhs, leaf("sign", op), rhs)).spelled("$op({$lhs},{$rhs})")
        }
        return serializeRow(row, boundVars, odeFuncs)
    }

    private fun findTopLevelRelationIndex(children: List<MathNode>): Int {
        var depth = 0
        for ((idx, node) in children.withIndex()) {
            when {
                node.isLParen() -> depth++
                node.isRParen() -> if (depth > 0) depth--
                depth == 0 && node is MathNode.Token && node.kind == TokenKind.RELATION -> return idx
            }
        }
        return -1
    }

    private fun serializeToken(
        token: MathNode.Token,
        boundVars: Set<String>,
        inBoundVarSlot: Boolean,
    ): String {
        if (token.kind == TokenKind.CONSTANT || token.kind == TokenKind.VARIABLE) {
            val isConst = OdeScopeResolver.isContextConstant(token, boundVars, inBoundVarSlot)
            if (isConst) {
                return when (token.text) {
                    "π", "pi", "\\pi" -> "\\pi"
                    "e", "\\e" -> "\\e"
                    "i", "\\i" -> "\\i"
                    "∞", "inf", "infty", "\\infty" -> "\\infty"
                    else -> token.text
                }
            }
            return token.text.removePrefix("\\")
        }
        return when (token.kind) {
            TokenKind.OPERATOR -> when (token.text) {
                "×", "·" -> "*"
                "÷", ":" -> "/"
                "−" -> "-"
                else -> token.text
            }

            TokenKind.RELATION -> when (token.text) {
                "≤" -> "<="
                "≥" -> ">="
                "≠" -> "!="
                else -> token.text
            }

            else -> token.text
        }
    }

    private fun endsWithIdentifierToken(wire: String): Boolean {
        if (wire.isEmpty()) return false
        var i = wire.lastIndex
        while (i >= 0 && (wire[i].isLetterOrDigit() || wire[i] == '_')) {
            if (wire[i].isLetter() || wire[i] == '_') return true
            i--
        }
        return false
    }

    private fun isNumericToken(node: MathNode): Boolean =
        node is MathNode.Token && (node.kind == TokenKind.DIGIT || node.kind == TokenKind.DECIMAL)

    private fun findFirstIncomplete(row: RowNode, path: SlotPath): InputValidation.Incomplete? {
        if (row.isEmpty) return InputValidation.Incomplete(path, IncompleteReason.EMPTY_SLOT, 0)
        for ((idx, child) in row.children.withIndex()) {
            for (slotIdx in child.activeSlotIndices()) {
                val childPath = path.child(idx, slotIdx)
                val emptyPath = child.slotAt(slotIdx).firstEmptySlotPath(childPath)
                if (emptyPath != null) {
                    return InputValidation.Incomplete(emptyPath, IncompleteReason.EMPTY_SLOT, 0)
                }
            }
        }
        val analysis = RowAnalyzer.analyze(row)
        for (diag in analysis.diagnostics) {
            val jumpPath = when (diag.reason) {
                IncompleteReason.MISSING_BASE,
                IncompleteReason.EMPTY_GROUP,
                IncompleteReason.EMPTY_SLOT,
                IncompleteReason.FUNC_NO_ARG,
                -> path

                IncompleteReason.TRAILING_OPERATOR,
                IncompleteReason.TOO_DEEP,
                IncompleteReason.TRAILING_RELATION,
                -> null
            }
            return InputValidation.Incomplete(jumpPath, diag.reason, diag.index)
        }
        for ((idx, child) in row.children.withIndex()) {
            for (slotIdx in child.activeSlotIndices()) {
                val sub = findFirstIncomplete(child.slotAt(slotIdx), path.child(idx, slotIdx))
                if (sub != null) return sub
            }
        }
        return null
    }
}
