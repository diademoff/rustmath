package org.rustmath.editor.io

import org.rustmath.editor.model.IncompleteReason
import org.rustmath.editor.model.InputValidation
import org.rustmath.editor.model.LimitDirection
import org.rustmath.editor.model.MathNode
import org.rustmath.editor.model.RowNode
import org.rustmath.editor.model.TokenKind

/**
 * Deterministic serializer from the structural 2D editor AST to `math-core` keyboard protocol syntax.
 */
object ProtocolSerializer {
    fun validate(root: RowNode): InputValidation {
        if (root.isEmpty) return InputValidation.Empty
        val emptySlot = root.firstEmptySlotPath()
        if (emptySlot != null) {
            return InputValidation.Incomplete(emptySlot, IncompleteReason.EMPTY_SLOT)
        }
        val trailing = findTrailingIncomplete(root)
        if (trailing != null) {
            return InputValidation.Incomplete(null, trailing)
        }
        return InputValidation.Ready(serialize(root))
    }

    fun serialize(root: RowNode): String {
        if (root.isEmpty) return ""
        return "{${serializeRow(root)}}"
    }

    fun serializeRow(row: RowNode): String {
        val sb = StringBuilder()
        for ((idx, node) in row.children.withIndex()) {
            val piece = serializeNode(node)
            if (idx > 0 && needsExplicitMultiplicationSpace(row.children[idx - 1], node)) {
                sb.append('*')
            }
            sb.append(piece)
        }
        return sb.toString()
    }

    private fun serializeNode(node: MathNode): String = when (node) {
        is MathNode.Token -> serializeToken(node)
        is MathNode.Fraction -> "frac({${serializeRow(node.num)}},{${serializeRow(node.den)}})"
        is MathNode.Power -> {
            val baseStr = serializePowerBase(node.base)
            val expInner = serializeRow(node.exp)
            val expStr = if (needsExpParens(node.exp)) "($expInner)" else expInner
            "$baseStr^$expStr"
        }

        is MathNode.Sqrt -> "root2({${serializeRow(node.radicand)}})"
        is MathNode.NthRoot -> "root({${serializeRow(node.degree)}},{${serializeRow(node.radicand)}})"
        is MathNode.Abs -> "abs({${serializeRow(node.inner)}})"
        is MathNode.Parens -> "(${serializeRow(node.inner)})"
        is MathNode.FuncCall -> {
            val renderedArgs = node.args.joinToString(",") { "{${serializeRow(it)}}" }
            "${node.name}($renderedArgs)"
        }

        is MathNode.SystemNode -> {
            val eqs = node.rows.joinToString(",") { row -> "{${serializeSystemEquation(row)}}" }
            "system($eqs)"
        }

        is MathNode.DerivNode ->
            "derivation_diff({${serializeRow(node.body)}},{${serializeRow(node.variable)}})"

        is MathNode.LimitNode -> {
            val kw = when (node.direction) {
                LimitDirection.BOTH -> "lim"
                LimitDirection.LEFT -> "lim_left"
                LimitDirection.RIGHT -> "lim_right"
            }
            "$kw({${serializeRow(node.variable)}},{${serializeRow(node.target)}},{${serializeRow(node.body)}})"
        }

        is MathNode.IntegralNode -> if (node.isDefinite) {
            "integral_def({${serializeRow(node.lower!!)}},{${serializeRow(node.upper!!)}},{${serializeRow(node.body)}},{${serializeRow(node.variable)}})"
        } else {
            "integral({${serializeRow(node.body)}},{${serializeRow(node.variable)}})"
        }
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

    private fun serializePowerBase(base: RowNode): String {
        val inner = serializeRow(base)
        if (base.size == 1) {
            val only = base.children[0]
            if (only is MathNode.Parens || only is MathNode.Token) return inner
        }
        if (base.children.all { it is MathNode.Token && (it.kind == TokenKind.DIGIT || it.kind == TokenKind.DECIMAL) }) {
            return inner
        }
        return "($inner)"
    }

    private fun needsExpParens(exp: RowNode): Boolean {
        if (exp.size <= 1) {
            val only = exp.children.firstOrNull() ?: return false
            return only is MathNode.Fraction || only is MathNode.Power
        }
        if (exp.children.all { it is MathNode.Token && (it.kind == TokenKind.DIGIT || it.kind == TokenKind.DECIMAL) }) {
            return false
        }
        return true
    }

    private fun serializeToken(token: MathNode.Token): String = when (token.kind) {
        TokenKind.CONSTANT -> when (token.text) {
            "π", "pi", "\\pi" -> "pi"
            "e", "\\e" -> "\\e"
            "i", "\\i" -> "\\i"
            "∞", "inf", "\\infty" -> "inf"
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

    private fun needsExplicitMultiplicationSpace(prev: MathNode, next: MathNode): Boolean {
        // Avoid merging two separate multi-char identifiers or a structural node followed by a digit (e.g. `frac(1,2)3`)
        val prevIsStructural = prev !is MathNode.Token
        val nextIsDigit = next is MathNode.Token && (next.kind == TokenKind.DIGIT || next.kind == TokenKind.DECIMAL)
        if (prevIsStructural && nextIsDigit) return true
        val prevIsConst = prev is MathNode.Token && prev.kind == TokenKind.CONSTANT
        val nextIsVarOrConst = next is MathNode.Token && (next.kind == TokenKind.VARIABLE || next.kind == TokenKind.CONSTANT)
        if (prevIsConst && (nextIsDigit || nextIsVarOrConst)) return true
        return false
    }

    private fun findTrailingIncomplete(row: RowNode): IncompleteReason? {
        val last = row.children.lastOrNull() ?: return IncompleteReason.EMPTY_SLOT
        if (last is MathNode.Token) {
            if (last.kind == TokenKind.OPERATOR) return IncompleteReason.TRAILING_OPERATOR
            if (last.kind == TokenKind.RELATION) return IncompleteReason.TRAILING_RELATION
        }
        for (child in row.children) {
            for (i in 0 until child.slotCount) {
                val sub = findTrailingIncomplete(child.slotAt(i))
                if (sub != null) return sub
            }
        }
        return null
    }
}
