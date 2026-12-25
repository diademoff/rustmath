package org.rustmath.editor.analysis

import org.rustmath.editor.model.MathNode
import org.rustmath.editor.model.RowNode
import org.rustmath.editor.model.TokenKind
import org.rustmath.editor.model.isAdditiveOrRelationToken
import org.rustmath.editor.model.isLParen
import org.rustmath.editor.model.isPostfixModifier
import org.rustmath.editor.model.isPrefixHead
import org.rustmath.editor.model.isRParen

/**
 * Analyzed application of a prefix head (`FuncHead`, `DerivHead`, `LimitHead`, `SigmaHead`)
 * inside a [RowNode], including optional attached `Sub`/`Sup` modifiers, explicit `(...)` or
 * implicit argument span, and introduced bound variable name (if any).
 */
data class HeadGroup(
    val headIdx: Int,
    val subIdx: Int,
    val supIdx: Int,
    val openParenIdx: Int,
    val closeParenIdx: Int,
    val argStart: Int,
    val argEnd: Int,
    val isImplicitArg: Boolean,
    val boundVarName: String? = null,
) {
    val afterHeadModsIdx: Int get() = maxOf(headIdx, subIdx, supIdx) + 1
    val hasExplicitParen: Boolean get() = openParenIdx >= 0
    val hasArg: Boolean get() = argStart >= 0 && argEnd > argStart
    val fullEnd: Int
        get() = when {
            closeParenIdx >= 0 -> closeParenIdx + 1
            openParenIdx >= 0 -> argEnd.coerceAtLeast(openParenIdx + 1)
            hasArg -> argEnd
            else -> afterHeadModsIdx
        }
}

internal data class HeadAnalysisResult(
    val groups: List<HeadGroup>,
    val byHead: Map<Int, HeadGroup>,
    val byOpen: Map<Int, HeadGroup>,
    val byClose: Map<Int, HeadGroup>,
    val forbiddenCaretIndices: Set<Int>,
    val boundVarsAtChild: Map<Int, Set<String>>,
)

internal object HeadGroupAnalyzer {
    fun analyze(
        children: List<MathNode>,
        segments: List<RowSegment>,
        openToClose: Map<Int, Int>,
    ): HeadAnalysisResult {
        val groups = mutableListOf<HeadGroup>()
        val byHead = linkedMapOf<Int, HeadGroup>()
        val byOpen = linkedMapOf<Int, HeadGroup>()
        val byClose = linkedMapOf<Int, HeadGroup>()
        val forbidden = linkedSetOf<Int>()
        val boundVarsAt = linkedMapOf<Int, MutableSet<String>>()

        for (seg in segments) {
            var i = seg.start
            while (i < seg.end) {
                val node = children[i]
                if (!node.isPrefixHead()) {
                    i++
                    continue
                }
                val group = buildHeadGroup(children, i, seg.end, openToClose)
                groups.add(group)
                byHead[i] = group
                if (group.subIdx >= 0) forbidden.add(group.subIdx)
                if (group.supIdx >= 0) forbidden.add(group.supIdx)
                if (group.openParenIdx >= 0) {
                    byOpen[group.openParenIdx] = group
                    forbidden.add(group.openParenIdx)
                }
                if (group.closeParenIdx >= 0) {
                    byClose[group.closeParenIdx] = group
                }
                val bound = group.boundVarName
                if (bound != null && group.hasArg) {
                    for (k in group.argStart until group.argEnd) {
                        boundVarsAt.getOrPut(k) { linkedSetOf() }.add(bound)
                    }
                }
                i++
            }
        }
        return HeadAnalysisResult(groups, byHead, byOpen, byClose, forbidden, boundVarsAt)
    }

    fun boundVariableName(node: MathNode): String? {
        val varRow: RowNode = when (node) {
            is MathNode.DerivHead -> node.variable
            is MathNode.LimitHead -> node.variable
            is MathNode.SigmaHead -> node.variable
            is MathNode.IntegralNode -> node.variable
            else -> return null
        }
        val only = varRow.children.singleOrNull() as? MathNode.Token ?: return null
        return if (only.kind == TokenKind.VARIABLE || only.kind == TokenKind.CONSTANT) only.text else null
    }

    private fun buildHeadGroup(
        children: List<MathNode>,
        headIdx: Int,
        segEnd: Int,
        openToClose: Map<Int, Int>,
        depth: Int = 0,
    ): HeadGroup {
        val head = children[headIdx]
        var cursor = headIdx + 1
        var subIdx = -1
        var supIdx = -1

        // Only `FuncHead` carries inline `Sub`/`Sup` modifiers (e.g. `log_2`, `sin^2`, `sin^-1`).
        if (head is MathNode.FuncHead) {
            if (cursor < segEnd && children[cursor] is MathNode.Sub) {
                subIdx = cursor++
            }
            if (cursor < segEnd && children[cursor] is MathNode.Sup) {
                supIdx = cursor++
            }
            if (subIdx < 0 && cursor < segEnd && children[cursor] is MathNode.Sub) {
                subIdx = cursor++
            }
        }

        val boundVar = boundVariableName(head)
        if (cursor < segEnd && children[cursor].isLParen()) {
            val openIdx = cursor
            val closeIdx = openToClose[openIdx] ?: -1
            val argStart = openIdx + 1
            val argEnd = if (closeIdx >= 0) closeIdx else segEnd
            return HeadGroup(
                headIdx = headIdx,
                subIdx = subIdx,
                supIdx = supIdx,
                openParenIdx = openIdx,
                closeParenIdx = closeIdx,
                argStart = argStart,
                argEnd = argEnd,
                isImplicitArg = false,
                boundVarName = boundVar,
            )
        }

        val (impStart, impEnd) = scanImplicitArg(
            children,
            cursor,
            segEnd,
            openToClose,
            isCalculusHead = head !is MathNode.FuncHead,
            depth = depth,
        )
        return HeadGroup(
            headIdx = headIdx,
            subIdx = subIdx,
            supIdx = supIdx,
            openParenIdx = -1,
            closeParenIdx = -1,
            argStart = impStart,
            argEnd = impEnd,
            isImplicitArg = impEnd > impStart,
            boundVarName = boundVar,
        )
    }

    /**
     * Scans an implicit function/operator argument when no `(` immediately follows the head:
     * - `sin x^2` -> `x^2`, `sin 30°` -> `30°`, `sin 2x` -> `2x`, `sin x cos x` -> stops before `cos`!
     * - Stops before another prefix head, `+`, `−`, `)`, relation, or comma.
     */
    private fun scanImplicitArg(
        children: List<MathNode>,
        start: Int,
        segEnd: Int,
        openToClose: Map<Int, Int>,
        isCalculusHead: Boolean,
        depth: Int = 0,
    ): Pair<Int, Int> {
        if (start >= segEnd) return -1 to -1
        var i = start
        // Optional leading unary minus (`sin -x`, `lim -1/x`).
        if (children[i].let { it is MathNode.Token && it.kind == TokenKind.OPERATOR && (it.text == "−" || it.text == "-") }) {
            i++
            if (i >= segEnd) return -1 to -1
        }
        val first = children[i]
        if (first.isAdditiveOrRelationToken() || first.isRParen() || first is MathNode.Token && first.kind == TokenKind.OPERATOR) {
            return -1 to -1
        }
        // Chained prefix functions (`ln cos x`, `cos ln (y/x)`) nest right-associatively.
        if (!isCalculusHead && first.isPrefixHead()) {
            if (first is MathNode.FuncHead && depth < 8) {
                val nested = buildHeadGroup(children, i, segEnd, openToClose, depth + 1)
                if (nested.hasArg) return start to nested.fullEnd
            }
            return -1 to -1
        }

        var end = i
        while (end < segEnd) {
            val cur = children[end]
            if (cur.isAdditiveOrRelationToken() || cur.isRParen()) break
            if (cur is MathNode.Token && cur.kind == TokenKind.OPERATOR && !isMulOp(cur)) break
            // Stop an implicit FuncHead argument at explicit multiplication before a prefix head
            // (`sin x · cos x`) or adjacent to a fraction (`cos \frac{1}{x^2} · \frac{1}{x^3}`,
            // `sin x · \frac{1}{x}`).
            if (!isCalculusHead && isMulOp(cur)) {
                val next = children.getOrNull(end + 1)
                if (next == null || next.isPrefixHead() || next.isAdditiveOrRelationToken() ||
                    next.isRParen() || first is MathNode.Fraction || next is MathNode.Fraction ||
                    isPrimeFollowed(children, end + 1, segEnd)
                ) {
                    break
                }
            }
            if (!isCalculusHead && end > i && cur.isPrefixHead()) break
            if (!isCalculusHead && end > i && hasImplicitArgAtom(children, i, end) &&
                isPrimeFollowed(children, end, segEnd)
            ) {
                break
            }
            if (cur.isLParen()) {
                if (!isCalculusHead && end > i && hasImplicitArgAtom(children, i, end)) break
                val close = openToClose[end]
                end = if (close != null) close + 1 else segEnd
                continue
            }
            end++
            while (end < segEnd && children[end].isPostfixModifier()) end++
        }
        while (end > start && isMulOp(children[end - 1])) end--
        return if (end > start) start to end else -1 to -1
    }

    private fun hasImplicitArgAtom(children: List<MathNode>, start: Int, end: Int): Boolean {
        for (idx in start until end) {
            val node = children[idx]
            when (node) {
                is MathNode.Token -> if (node.kind == TokenKind.VARIABLE) return true
                is MathNode.Fraction -> if (rowContainsVariable(node.num) || rowContainsVariable(node.den)) return true
                is MathNode.Root, is MathNode.Abs -> return true
                else -> Unit
            }
        }
        return false
    }

    private fun rowContainsVariable(row: RowNode): Boolean =
        row.children.any { child ->
            when (child) {
                is MathNode.Token -> child.kind == TokenKind.VARIABLE
                else -> child.activeSlotIndices().any { rowContainsVariable(child.slotAt(it)) }
            }
        }

    private fun isMulOp(node: MathNode): Boolean =
        node is MathNode.Token && node.kind == TokenKind.OPERATOR &&
            (node.text == "·" || node.text == "×" || node.text == "*")

    private fun isPrimeFollowed(children: List<MathNode>, idx: Int, segEnd: Int): Boolean {
        if (idx + 1 >= segEnd) return false
        val next = children[idx + 1]
        return next is MathNode.Token && (next.text == "′" || next.text == "″" || next.text == "'")
    }
}
