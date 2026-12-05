package org.rustmath.editor.engine

import org.rustmath.editor.model.Cursor
import org.rustmath.editor.model.MathNode
import org.rustmath.editor.model.RowNode
import org.rustmath.editor.model.Selection
import org.rustmath.editor.model.TokenKind
import org.rustmath.editor.model.TreeOps
import org.rustmath.editor.model.isAdditiveOrRelationToken
import org.rustmath.editor.model.isRelationToken

object SelectionOps {
    /**
     * Expands the current selection outward by one semantic level:
     * 1. Collapsed cursor -> adjacent atomic number / node.
     * 2. Number / single atom -> enclosing multiplicative term (e.g., `2x^2`).
     * 3. Multiplicative term -> full additive side (e.g., `2x + 3` before `=`).
     * 4. Side -> entire current slot (`[0, row.size)`).
     * 5. Entire current slot -> enclosing parent structural node (e.g., inner `Fraction` inside a 3-story fraction).
     */
    fun expandSelection(root: RowNode, selection: Selection): Selection {
        val range = TreeOps.normalizeSelection(root, selection)
        val row = TreeOps.rowAt(root, range.path) ?: return selection

        if (row.isEmpty) {
            return liftToParentNode(root, range.path) ?: selection
        }

        if (range.isEmpty) {
            val targetIdx = if (range.start > 0) range.start - 1 else 0
            val (aStart, aEnd) = atomBoundsAt(row, targetIdx)
            return Selection.range(range.path, aStart, aEnd)
        }

        // Level: expand to full multiplicative term
        val (termStart, termEnd) = multiplicativeTermBounds(row, range.start, range.end)
        if (termStart < range.start || termEnd > range.end) {
            return Selection.range(range.path, termStart, termEnd)
        }

        // Level: expand to full equation/inequality side
        val (sideStart, sideEnd) = relationSideBounds(row, range.start, range.end)
        if (sideStart < range.start || sideEnd > range.end) {
            return Selection.range(range.path, sideStart, sideEnd)
        }

        // Level: expand to full current slot
        if (range.start > 0 || range.end < row.size) {
            return Selection.range(range.path, 0, row.size)
        }

        // Level: full slot already selected -> select the enclosing parent node in its parent row
        return liftToParentNode(root, range.path) ?: selection
    }

    /**
     * Shrinks the current selection inward by one structural level, or collapses to focus.
     */
    fun shrinkSelection(root: RowNode, selection: Selection): Selection {
        val range = TreeOps.normalizeSelection(root, selection)
        if (range.isEmpty) return selection
        val row = TreeOps.rowAt(root, range.path) ?: return Selection.collapsed(selection.focus)

        // If a single structural node is selected, descend into its primary slot selected in full
        if (range.length == 1) {
            val node = row.children[range.start]
            if (node.slotCount > 0) {
                val primaryIdx = node.primarySlotIndex
                val primaryRow = node.slotAt(primaryIdx)
                val childPath = range.path.child(range.start, primaryIdx)
                return if (primaryRow.isEmpty) {
                    Selection.collapsed(childPath, 0)
                } else {
                    Selection.range(childPath, 0, primaryRow.size)
                }
            }
        }

        // Otherwise collapse to end of current range
        return Selection.collapsed(Cursor(range.path, range.end))
    }

    /**
     * Selects the entire current slot; if already fully selected, lifts to the enclosing parent node.
     */
    fun selectCurrentSlot(root: RowNode, selection: Selection): Selection {
        val range = TreeOps.normalizeSelection(root, selection)
        val row = TreeOps.rowAt(root, range.path) ?: return selection
        if (row.isEmpty) {
            return liftToParentNode(root, range.path) ?: selection
        }
        return if (range.start == 0 && range.end == row.size) {
            liftToParentNode(root, range.path) ?: selection
        } else {
            Selection.range(range.path, 0, row.size)
        }
    }

    private fun liftToParentNode(root: RowNode, path: org.rustmath.editor.model.SlotPath): Selection? {
        val parentPath = path.parent() ?: return null
        val step = path.lastStep() ?: return null
        val parentRow = TreeOps.rowAt(root, parentPath) ?: return null
        if (step.nodeIndex !in 0 until parentRow.size) return null
        return Selection.range(parentPath, step.nodeIndex, step.nodeIndex + 1)
    }

    fun atomBoundsAt(row: RowNode, index: Int): Pair<Int, Int> {
        val node = row.children[index]
        if (node is MathNode.Token && (node.kind == TokenKind.DIGIT || node.kind == TokenKind.DECIMAL)) {
            var start = index
            while (start > 0 && isNumericToken(row.children[start - 1])) start--
            var end = index + 1
            while (end < row.size && isNumericToken(row.children[end])) end++
            return start to end
        }
        return index to (index + 1)
    }

    fun precedingTermBounds(row: RowNode, cursorIndex: Int): Pair<Int, Int>? {
        if (cursorIndex <= 0) return null
        val prev = row.children[cursorIndex - 1]
        if (prev.isAdditiveOrRelationToken()) return null
        if (prev is MathNode.Token && prev.kind == TokenKind.OPERATOR) return null

        var start = cursorIndex - 1
        while (start > 0) {
            val candidate = row.children[start - 1]
            if (candidate.isAdditiveOrRelationToken()) break
            if (candidate is MathNode.Token && candidate.kind == TokenKind.OPERATOR &&
                candidate.text != "*" && candidate.text != "×" && candidate.text != "·"
            ) {
                break
            }
            start--
        }
        return start to cursorIndex
    }

    fun followingTermBounds(row: RowNode, startIndex: Int): Pair<Int, Int>? {
        if (startIndex >= row.size) return null
        val first = row.children[startIndex]
        if (first.isAdditiveOrRelationToken()) return null
        if (first is MathNode.Token && first.kind == TokenKind.OPERATOR) return null

        var end = startIndex + 1
        while (end < row.size) {
            val candidate = row.children[end]
            if (candidate.isAdditiveOrRelationToken()) break
            if (candidate is MathNode.Token && candidate.kind == TokenKind.OPERATOR &&
                candidate.text != "*" && candidate.text != "×" && candidate.text != "·"
            ) {
                break
            }
            end++
        }
        return startIndex to end
    }

    private val SLURPABLE_BINARY_OPS = setOf("+", "-", "−", "*", "×", "·", "/", "÷")

    /**
     * Resolves the contiguous node range to pull into a wrapper during `SlurpRight`.
     * When [allowLeadingBinaryOp] is true, pulls a binary operator (`+`, `-`, `*`, `/`, etc.)
     * together with its following term as one atomic unit, while never crossing relations.
     */
    fun followingSlurpBounds(
        row: RowNode,
        startIndex: Int,
        allowLeadingBinaryOp: Boolean,
    ): Pair<Int, Int>? {
        followingTermBounds(row, startIndex)?.let { return it }
        if (!allowLeadingBinaryOp || startIndex >= row.size) return null
        val op = row.children[startIndex] as? MathNode.Token ?: return null
        if (op.kind != TokenKind.OPERATOR || op.text !in SLURPABLE_BINARY_OPS) return null
        val term = followingTermBounds(row, startIndex + 1) ?: return null
        return startIndex to term.second
    }

    fun precedingAtomBounds(row: RowNode, cursorIndex: Int): Pair<Int, Int>? {
        if (cursorIndex <= 0) return null
        val prev = row.children[cursorIndex - 1]
        if (prev is MathNode.Token && (prev.kind == TokenKind.OPERATOR || prev.kind == TokenKind.RELATION || prev.kind == TokenKind.COMMA)) {
            return null
        }
        return atomBoundsAt(row, cursorIndex - 1)
    }

    private fun multiplicativeTermBounds(row: RowNode, start: Int, end: Int): Pair<Int, Int> {
        var s = start
        var e = end
        // Do not expand past a relation or additive boundary if the selection itself stays within one term
        for (i in start until end) {
            if (row.children[i].isAdditiveOrRelationToken()) return start to end
        }
        while (s > 0 && !row.children[s - 1].isAdditiveOrRelationToken()) s--
        while (e < row.size && !row.children[e].isAdditiveOrRelationToken()) e++
        return s to e
    }

    private fun relationSideBounds(row: RowNode, start: Int, end: Int): Pair<Int, Int> {
        for (i in start until end) {
            if (row.children[i].isRelationToken()) return start to end
        }
        var s = start
        var e = end
        while (s > 0 && !row.children[s - 1].isRelationToken()) s--
        while (e < row.size && !row.children[e].isRelationToken()) e++
        return s to e
    }

    private fun isNumericToken(node: MathNode): Boolean =
        node is MathNode.Token && (node.kind == TokenKind.DIGIT || node.kind == TokenKind.DECIMAL)
}
