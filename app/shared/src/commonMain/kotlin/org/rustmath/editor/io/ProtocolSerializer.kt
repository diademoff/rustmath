package org.rustmath.editor.io

import org.rustmath.editor.analysis.RowAnalyzer
import org.rustmath.editor.analysis.RowSegment
import org.rustmath.editor.model.BinomKind
import org.rustmath.editor.model.IncompleteReason
import org.rustmath.editor.model.InputValidation
import org.rustmath.editor.model.LimitDirection
import org.rustmath.editor.model.MathNode
import org.rustmath.editor.model.RowNode
import org.rustmath.editor.model.SlotPath
import org.rustmath.editor.model.TokenKind
import org.rustmath.editor.model.isLParen
import org.rustmath.editor.model.isRParen

/**
 * Deterministic serializer from AST v2 to `math-core` keyboard protocol syntax,
 * powered by [RowAnalyzer] so paren matching, ghosts, and postfix bases share one truth.
 */
object ProtocolSerializer {
    private data class WireItem(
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

    fun validate(root: RowNode): InputValidation {
        if (root.isEmpty) return InputValidation.Empty
        findFirstIncomplete(root, SlotPath())?.let { return it }
        return InputValidation.Ready(serialize(root))
    }

    fun serialize(root: RowNode): String {
        if (root.isEmpty) return ""
        return "{${serializeRow(root)}}"
    }

    fun serializeRow(row: RowNode): String {
        if (row.isEmpty) return ""
        val analysis = RowAnalyzer.analyze(row)
        val sb = StringBuilder()
        for ((segIdx, seg) in analysis.segments.withIndex()) {
            if (segIdx > 0) {
                val sepIdx = analysis.segments[segIdx - 1].end
                if (sepIdx < row.size) {
                    val sepNode = row.children[sepIdx]
                    if (sepNode is MathNode.Token) sb.append(serializeToken(sepNode))
                }
            }
            if (!seg.isEmpty) {
                sb.append(serializeSegment(row, seg))
            }
        }
        return sb.toString()
    }

    private fun serializeSegment(row: RowNode, seg: RowSegment): String {
        val analysis = RowAnalyzer.analyze(row)
        val ghostOpenCount = analysis.ghostOpensAt[seg.start]?.size ?: 0
        val stack = ArrayDeque<MutableList<WireItem>>()
        stack.addLast(mutableListOf())
        repeat(ghostOpenCount) { stack.addLast(mutableListOf()) }

        var i = seg.start
        while (i < seg.end) {
            val node = row.children[i]
            when {
                node.isLParen() -> {
                    stack.addLast(mutableListOf())
                    i++
                }

                node.isRParen() -> {
                    if (stack.size > 1) {
                        val inner = joinItems(stack.removeLast())
                        stack.last().add(
                            WireItem(
                                wire = "($inner)",
                                isParenGroup = true,
                                isAtomicForPower = true,
                            ),
                        )
                    }
                    i++
                }

                isNumericToken(node) -> {
                    val numSb = StringBuilder()
                    while (i < seg.end && isNumericToken(row.children[i])) {
                        numSb.append((row.children[i] as MathNode.Token).text)
                        i++
                    }
                    stack.last().add(WireItem(wire = numSb.toString(), isNumber = true, isAtomicForPower = true))
                }

                node is MathNode.Sup -> {
                    foldSup(stack.last(), node)
                    i++
                }

                node is MathNode.Sub -> {
                    foldSub(stack.last(), node)
                    i++
                }

                node is MathNode.Token && node.kind == TokenKind.POSTFIX -> {
                    foldPostfixToken(stack.last(), node.text)
                    i++
                }

                else -> {
                    stack.last().add(nodeToWireItem(node))
                    i++
                }
            }
        }

        // Ghost closing `)` at segment end completes any unclosed `(` groups for wire protocol & live-solve.
        while (stack.size > 1) {
            val inner = joinItems(stack.removeLast())
            stack.last().add(
                WireItem(
                    wire = "($inner)",
                    isParenGroup = true,
                    isAtomicForPower = true,
                ),
            )
        }
        return joinItems(stack.last())
    }

    private fun foldSup(items: MutableList<WireItem>, sup: MathNode.Sup) {
        val expInner = serializeRow(sup.exp)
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

    private fun foldSub(items: MutableList<WireItem>, sub: MathNode.Sub) {
        val subStr = serializeRow(sub.sub)
        val prev = items.removeLastOrNull()
        if (prev == null || prev.isOperator) {
            if (prev != null) items.add(prev)
            items.add(WireItem(wire = "_$subStr", isAtomicForPower = true))
            return
        }
        items.add(
            WireItem(
                wire = "${prev.wire}_$subStr",
                isAtomicForPower = true,
            ),
        )
    }

    private fun foldPostfixToken(items: MutableList<WireItem>, symbol: String) {
        val prev = items.removeLastOrNull()
        if (prev == null || prev.isOperator) {
            if (prev != null) items.add(prev)
            items.add(WireItem(wire = symbol, isAtomicForPower = false))
            return
        }
        val wrapped = when (symbol) {
            "!" -> WireItem(
                wire = "factorial({${prev.wire}})",
                isAtomicForPower = false,
                explicitMulBefore = true,
            )

            "°" -> WireItem(
                wire = "deg({${prev.wire}})",
                isAtomicForPower = false,
                explicitMulBefore = true,
            )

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

    private fun nodeToWireItem(node: MathNode): WireItem = when (node) {
        is MathNode.Token -> {
            val w = serializeToken(node)
            WireItem(
                wire = w,
                isOperator = node.kind == TokenKind.OPERATOR,
                isSingleLetterVar = node.kind == TokenKind.VARIABLE && node.text.length == 1,
                isConstant = node.kind == TokenKind.CONSTANT,
                isAtomicForPower = node.kind != TokenKind.OPERATOR,
            )
        }

        is MathNode.Fraction -> WireItem(
            wire = "frac({${serializeRow(node.num)}},{${serializeRow(node.den)}})",
            isAtomicForPower = false,
        )

        is MathNode.Root -> {
            val w = if (node.degree == null) {
                "root2({${serializeRow(node.radicand)}})"
            } else {
                "root({${serializeRow(node.degree)}},{${serializeRow(node.radicand)}})"
            }
            WireItem(wire = w, isAtomicForPower = false)
        }

        is MathNode.Abs -> WireItem(wire = "abs({${serializeRow(node.inner)}})", isAtomicForPower = false)
        is MathNode.Binom -> {
            val fn = if (node.kind == BinomKind.CHOOSE) "choose" else "permutation"
            WireItem(wire = "$fn({${serializeRow(node.n)}},{${serializeRow(node.k)}})", isAtomicForPower = false)
        }

        is MathNode.MatrixNode -> {
            val rowsWire = node.rows.joinToString(",") { r ->
                "{mat_row(${r.joinToString(",") { cell -> "{${serializeRow(cell)}}" }})}"
            }
            WireItem(wire = "mat($rowsWire)", isAtomicForPower = false)
        }

        is MathNode.FuncCall -> {
            val w = if (node.name == "log" && node.args.size == 2) {
                "log({${serializeRow(node.args[1])}},{${serializeRow(node.args[0])}})"
            } else {
                val renderedArgs = node.args.joinToString(",") { "{${serializeRow(it)}}" }
                "${node.name}($renderedArgs)"
            }
            WireItem(
                wire = w,
                isAtomicForPower = false,
                explicitMulBefore = node.name in EXPLICIT_MUL_BEFORE_FUNCS,
            )
        }

        is MathNode.SystemNode -> {
            val eqs = node.rows.joinToString(",") { r -> "{${serializeSystemEquation(r)}}" }
            WireItem(wire = "system($eqs)", isAtomicForPower = false)
        }

        is MathNode.DerivNode -> WireItem(
            wire = "derivation_diff({${serializeRow(node.variable)}},{${serializeRow(node.body)}})",
            isAtomicForPower = false,
        )

        is MathNode.LimitNode -> {
            val kw = when (node.direction) {
                LimitDirection.BOTH -> "lim"
                LimitDirection.LEFT -> "lim_left"
                LimitDirection.RIGHT -> "lim_right"
            }
            WireItem(
                wire = "$kw({${serializeRow(node.variable)}},{${serializeRow(node.target)}},{${serializeRow(node.body)}})",
                isAtomicForPower = false,
            )
        }

        is MathNode.IntegralNode -> {
            val w = if (node.isDefinite) {
                "integral_def({${serializeRow(node.lower!!)}},{${serializeRow(node.upper!!)}},{${serializeRow(node.body)}},{${serializeRow(node.variable)}})"
            } else {
                "integral({${serializeRow(node.body)}},{${serializeRow(node.variable)}})"
            }
            WireItem(wire = w, isAtomicForPower = false)
        }

        is MathNode.Sup, is MathNode.Sub -> WireItem(wire = "", isAtomicForPower = false)
    }

    private fun joinItems(items: List<WireItem>): String {
        if (items.isEmpty()) return ""
        val sb = StringBuilder()
        for ((idx, item) in items.withIndex()) {
            if (idx > 0) {
                val sep = multiplicationSeparator(items[idx - 1], item)
                if (sep.isNotEmpty()) sb.append(sep)
            }
            sb.append(item.wire)
        }
        return sb.toString()
    }

    private fun multiplicationSeparator(prev: WireItem, next: WireItem): String {
        if (prev.isOperator || next.isOperator) return ""
        if (prev.wire == "_" || next.wire == "_") return ""
        if (next.explicitMulBefore) return "*"
        // Any identifier-ending segment before `(` would be parsed as a function call unless separated by `*`.
        if (next.wire.startsWith("(") && endsWithIdentifierToken(prev.wire)) return "*"
        if (prev.isNumber) {
            if (next.isSingleLetterVar || next.isConstant || next.isParenGroup) return ""
            if (next.isPower && next.wire.isNotEmpty() && next.wire[0].isLetter()) return ""
        }
        if (prev.isParenGroup && next.isParenGroup) return ""
        return " "
    }

    private fun serializeSystemEquation(row: RowNode): String {
        val relIdx = row.children.indexOfFirst { it is MathNode.Token && it.kind == TokenKind.RELATION }
        if (relIdx in 1 until row.children.lastIndex) {
            val op = serializeToken(row.children[relIdx] as MathNode.Token)
            val lhs = serializeRow(RowNode(row.children.subList(0, relIdx)))
            val rhs = serializeRow(RowNode(row.children.subList(relIdx + 1, row.children.size)))
            return "$op({$lhs},{$rhs})"
        }
        return serializeRow(row)
    }

    private fun needsExpParens(exp: RowNode): Boolean {
        if (exp.isEmpty) return false
        if (exp.size == 1) {
            val only = exp.children[0]
            return only is MathNode.Fraction || only is MathNode.Sup
        }
        if (exp.children.all(::isNumericToken)) return false
        if (exp.size == 2 && exp.children[0] is MathNode.Token && exp.children[1] is MathNode.Sub) return false
        return true
    }

    private fun serializeToken(token: MathNode.Token): String = when (token.kind) {
        TokenKind.CONSTANT -> when (token.text) {
            "π", "pi", "\\pi" -> "\\pi"
            "e", "\\e" -> "\\e"
            "i", "\\i" -> "\\i"
            "∞", "inf", "infty", "\\infty" -> "\\infty"
            else -> token.text
        }

        TokenKind.OPERATOR -> when (token.text) {
            "×", "·" -> "*"
            "÷" -> "/"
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
        // Prioritize real empty slots in children before trailing/structural diagnostics in this row.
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

    private val EXPLICIT_MUL_BEFORE_FUNCS = setOf(
        "factorial", "derivation_prime", "derivation2_prime", "deg",
    )
}
