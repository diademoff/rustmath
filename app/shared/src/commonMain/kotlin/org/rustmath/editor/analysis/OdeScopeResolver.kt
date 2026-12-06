package org.rustmath.editor.analysis

import org.rustmath.editor.model.MathNode
import org.rustmath.editor.model.RowNode
import org.rustmath.editor.model.TokenKind

/**
 * Contextual scope analysis shared across layout/rendering (`ui.math`) and serialization (`editor.io`):
 * 1. Scope-based `e`/`i` resolution: inside a binder's variable slot or bound scope (`Σ`, `lim`, `d/dx`, `∫…dx`),
 *    `e`/`i` act as italic variables; otherwise they act as upright mathematical constants (`\e`, `\i`).
 * 2. ODE dependent-variable detection inside a `SystemNode`: any single-letter variable differentiated via
 *    `y′`/`y″` or `d/dx(y)` causes `y(0)` in sibling equations to serialize as `function({y},{0})`.
 */
object OdeScopeResolver {
    fun isSingleLetterIdent(text: String): Boolean =
        text.length == 1 && text[0].isLetter()

    fun isContextConstant(
        token: MathNode.Token,
        boundVars: Set<String>,
        inBoundVarSlot: Boolean,
    ): Boolean {
        if (token.kind == TokenKind.CONSTANT) {
            if (token.text == "e" || token.text == "\\e") return !inBoundVarSlot && "e" !in boundVars
            if (token.text == "i" || token.text == "\\i") return !inBoundVarSlot && "i" !in boundVars
            return true
        }
        if (token.kind == TokenKind.VARIABLE) {
            if (token.text == "e") return !inBoundVarSlot && "e" !in boundVars
            if (token.text == "i") return !inBoundVarSlot && "i" !in boundVars
        }
        return false
    }

    fun isBoundOrFreeVariable(
        token: MathNode.Token,
        boundVars: Set<String>,
        inBoundVarSlot: Boolean,
    ): Boolean = !isContextConstant(token, boundVars, inBoundVarSlot) &&
        (token.kind == TokenKind.VARIABLE || (token.kind == TokenKind.CONSTANT && (token.text == "e" || token.text == "i")))

    fun collectOdeDependentVars(system: MathNode.SystemNode): Set<String> {
        val vars = linkedSetOf<String>()
        for (row in system.rows) {
            scanRowForDifferentiatedVars(row, vars)
        }
        return vars
    }

    private fun scanRowForDifferentiatedVars(row: RowNode, out: MutableSet<String>) {
        val analysis = RowAnalyzer.analyze(row)
        for ((idx, child) in row.children.withIndex()) {
            // `y′` or `y″`: prime postfix attached to a single-letter variable `y`.
            if (child is MathNode.Token && child.kind == TokenKind.POSTFIX && (child.text == "′" || child.text == "″")) {
                val binding = analysis.postfixBindings[idx]
                if (binding != null && binding.hasBase) {
                    val base = row.children[binding.baseStart] as? MathNode.Token
                    if (base != null && base.kind == TokenKind.VARIABLE && isSingleLetterIdent(base.text)) {
                        out.add(base.text)
                    }
                }
            }
            // `d/dx(y)` or `d^2/dx^2(y)`: DerivHead applied to a single-letter variable `y`.
            if (child is MathNode.DerivHead) {
                val group = analysis.headGroupByHead[idx]
                if (group != null && group.hasArg && group.argEnd - group.argStart == 1) {
                    val target = row.children[group.argStart] as? MathNode.Token
                    if (target != null && target.kind == TokenKind.VARIABLE && isSingleLetterIdent(target.text)) {
                        out.add(target.text)
                    }
                }
            }
            for (slotIdx in child.activeSlotIndices()) {
                scanRowForDifferentiatedVars(child.slotAt(slotIdx), out)
            }
        }
    }

    fun boundVarNameFor(node: MathNode): String? = HeadGroupAnalyzer.boundVariableName(node)
}
