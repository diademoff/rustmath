package org.rustmath.editor.engine

import org.rustmath.editor.analysis.RowAnalyzer
import org.rustmath.editor.model.Cursor
import org.rustmath.editor.model.MathNode
import org.rustmath.editor.model.RowNode
import org.rustmath.editor.model.Selection
import org.rustmath.editor.model.SlotPath
import org.rustmath.editor.model.TokenKind
import org.rustmath.editor.model.TreeOps
import org.rustmath.editor.model.isAdditiveOrRelationToken
import org.rustmath.editor.model.isLParen
import org.rustmath.editor.model.isPostfixModifier
import org.rustmath.editor.model.isPrefixHead
import org.rustmath.editor.model.isRParen
import org.rustmath.editor.model.isRelationToken

object SelectionOps {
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

        val (balStart, balEnd) = balanceParenRange(row, range.start, range.end)
        if (balStart < range.start || balEnd > range.end) {
            return Selection.range(range.path, balStart, balEnd)
        }

        val (termStart, termEnd) = multiplicativeTermBounds(row, range.start, range.end)
        if (termStart < range.start || termEnd > range.end) {
            return Selection.range(range.path, termStart, termEnd)
        }

        val (sideStart, sideEnd) = relationSideBounds(row, range.start, range.end)
        if (sideStart < range.start || sideEnd > range.end) {
            return Selection.range(range.path, sideStart, sideEnd)
        }

        if (range.start > 0 || range.end < row.size) {
            return Selection.range(range.path, 0, row.size)
        }

        return liftToParentNode(root, range.path) ?: selection
    }

    fun shrinkSelection(root: RowNode, selection: Selection): Selection {
        val range = TreeOps.normalizeSelection(root, selection)
        if (range.isEmpty) return selection
        val row = TreeOps.rowAt(root, range.path) ?: return Selection.collapsed(selection.focus)

        val analysis = RowAnalyzer.analyze(row)
        val headGroup = analysis.headGroupByHead[range.start]
        if (headGroup != null && headGroup.fullEnd == range.end && headGroup.hasArg) {
            return Selection.range(range.path, headGroup.argStart, headGroup.argEnd)
        }
        if (analysis.isOuterMatchedPair(range.start, range.end)) {
            val innerStart = range.start + 1
            val innerEnd = range.end - 1
            return if (innerStart >= innerEnd) {
                Selection.collapsed(Cursor(range.path, innerStart))
            } else {
                Selection.range(range.path, innerStart, innerEnd)
            }
        }

        if (range.length == 1) {
            val node = row.children[range.start]
            val active = node.activeSlotIndices()
            if (active.isNotEmpty()) {
                val primaryIdx = if (node.hasSlot(node.primarySlotIndex)) node.primarySlotIndex else active.first()
                val primaryRow = node.slotAt(primaryIdx)
                val childPath = range.path.child(range.start, primaryIdx)
                return if (primaryRow.isEmpty) {
                    Selection.collapsed(childPath, 0)
                } else {
                    Selection.range(childPath, 0, primaryRow.size)
                }
            }
        }

        return Selection.collapsed(Cursor(range.path, range.end))
    }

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

    /**
     * Resolves an arbitrary pointer/handle drag from [anchor] to [focus] into a selection
     * snapped strictly to balanced parentheses and prefix-head group boundaries
     * (`TreeOps.normalizeSelection` lifts cross-slot endpoints to their Lowest Common Ancestor).
     */
    fun balancedSelection(root: RowNode, anchor: Cursor, focus: Cursor): Selection {
        val clampedAnchor = TreeOps.clampCursor(root, anchor)
        val clampedFocus = TreeOps.clampCursor(root, focus)
        if (clampedAnchor == clampedFocus) return Selection.collapsed(clampedFocus)
        val raw = TreeOps.normalizeSelection(root, Selection(clampedAnchor, clampedFocus))
        if (raw.isEmpty) return Selection.collapsed(clampedFocus)
        val row = TreeOps.rowAt(root, raw.path) ?: return Selection.collapsed(clampedFocus)
        val (balStart, balEnd) = balanceParenRange(row, raw.start, raw.end)
        val common = raw.path.depth
        val idxA = if (common < clampedAnchor.path.depth) clampedAnchor.path.steps[common].nodeIndex else clampedAnchor.index
        val idxB = if (common < clampedFocus.path.depth) clampedFocus.path.steps[common].nodeIndex else clampedFocus.index
        val reversed = idxB < idxA ||
            (idxB == idxA && clampedFocus.path.depth == common && clampedAnchor.path.depth > common)
        return if (reversed) {
            Selection(anchor = Cursor(raw.path, balEnd), focus = Cursor(raw.path, balStart))
        } else {
            Selection.range(raw.path, balStart, balEnd)
        }
    }

    /**
     * Computes the balanced atomic span around [index], including matched `(...)` pairs,
     * prefix head calls (`sin(x)`, `log₂(x)`), and attached postfix modifiers (`Sup`, `Sub`, `!`, `′`, `°`).
     */
    fun atomBoundsAt(row: RowNode, index: Int): Pair<Int, Int> {
        val analysis = RowAnalyzer.analyze(row)
        val node = row.children[index]
        var start: Int
        var end: Int
        when {
            node.isPrefixHead() -> {
                val g = analysis.headGroupByHead[index]
                start = index
                end = g?.fullEnd ?: (index + 1)
            }

            node.isPostfixModifier() -> {
                val binding = analysis.postfixBindings[index]
                if (binding != null && binding.hasBase) {
                    start = binding.baseStart
                    end = index + 1
                } else {
                    start = index
                    end = index + 1
                }
            }

            node.isLParen() && analysis.openToClose.containsKey(index) -> {
                val g = analysis.headGroupByOpen[index]
                start = g?.headIdx ?: index
                end = analysis.openToClose.getValue(index) + 1
            }

            node.isRParen() && analysis.closeToOpen.containsKey(index) -> {
                val g = analysis.headGroupByClose[index]
                start = g?.headIdx ?: analysis.closeToOpen.getValue(index)
                end = index + 1
            }

            isNumericToken(node) -> {
                start = index
                while (start > 0 && isNumericToken(row.children[start - 1])) start--
                end = index + 1
                while (end < row.size && isNumericToken(row.children[end])) end++
            }

            else -> {
                start = index
                end = index + 1
            }
        }
        while (end < row.size && row.children[end].isPostfixModifier()) {
            val b = analysis.postfixBindings[end]
            if (b != null && b.hasBase && b.baseStart >= start) {
                end++
            } else {
                break
            }
        }
        return start to end
    }

    /**
     * Finds the balanced preceding multiplicative term ending at [cursorIndex],
     * keeping prefix head groups (`sin(x)`, `log₂(x)`) and matched `(...)` intact.
     */
    fun precedingTermBounds(row: RowNode, cursorIndex: Int): Pair<Int, Int>? {
        if (cursorIndex <= 0) return null
        val prev = row.children[cursorIndex - 1]
        if (prev.isAdditiveOrRelationToken() || prev.isLParen()) return null
        if (prev is MathNode.Token && prev.kind == TokenKind.OPERATOR) return null

        val analysis = RowAnalyzer.analyze(row)
        var start = cursorIndex - 1
        while (start >= 0) {
            val candidate = row.children[start]
            if (candidate.isRParen()) {
                val headGroup = analysis.headGroupByClose[start]
                val openIdx = analysis.closeToOpen[start]
                val jumpTo = headGroup?.headIdx ?: openIdx
                if (jumpTo != null) {
                    start = jumpTo
                    if (start == 0) break
                    val before = row.children[start - 1]
                    if (stopsTermLeft(before) || before.isLParen()) break
                    start--
                    continue
                }
                start++
                break
            }
            if (candidate.isLParen()) {
                start++
                break
            }
            if (stopsTermLeft(candidate)) {
                start++
                break
            }
            if (start == 0) break
            val before = row.children[start - 1]
            if (stopsTermLeft(before) || before.isLParen()) break
            start--
        }
        return if (start < cursorIndex) start to cursorIndex else null
    }

    fun followingTermBounds(row: RowNode, startIndex: Int): Pair<Int, Int>? {
        if (startIndex >= row.size) return null
        val first = row.children[startIndex]
        if (first.isAdditiveOrRelationToken() || first.isRParen()) return null
        if (first is MathNode.Token && first.kind == TokenKind.OPERATOR) return null

        val analysis = RowAnalyzer.analyze(row)
        var end = startIndex
        while (end < row.size) {
            val candidate = row.children[end]
            if (candidate.isPrefixHead()) {
                val g = analysis.headGroupByHead[end]
                if (g != null && g.fullEnd > end) {
                    end = g.fullEnd
                    continue
                }
            }
            if (candidate.isLParen()) {
                val closeIdx = analysis.openToClose[end]
                if (closeIdx != null) {
                    end = closeIdx + 1
                    continue
                }
                break
            }
            if (candidate.isRParen()) break
            if (end > startIndex && stopsTermRight(candidate)) break
            end++
        }
        return if (end > startIndex) startIndex to end else null
    }

    private val SLURPABLE_BINARY_OPS = setOf("+", "-", "−", "*", "×", "·", "/", "÷")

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

    fun balanceParenRange(row: RowNode, start: Int, end: Int): Pair<Int, Int> {
        val analysis = RowAnalyzer.analyze(row)
        var s = start
        var e = end
        var changed = true
        while (changed) {
            changed = false
            for (i in s until e) {
                val close = analysis.openToClose[i]
                if (close != null && close >= e) {
                    e = close + 1
                    changed = true
                }
                val open = analysis.closeToOpen[i]
                if (open != null && open < s) {
                    s = open
                    changed = true
                }
                val headByOpen = analysis.headGroupByOpen[i]
                if (headByOpen != null && headByOpen.headIdx < s) {
                    s = headByOpen.headIdx
                    changed = true
                }
                val headByHead = analysis.headGroupByHead[i]
                if (headByHead != null && headByHead.fullEnd > e) {
                    e = headByHead.fullEnd
                    changed = true
                }
            }
        }
        return s to e
    }

    private fun liftToParentNode(root: RowNode, path: SlotPath): Selection? {
        val parentPath = path.parent() ?: return null
        val step = path.lastStep() ?: return null
        val parentRow = TreeOps.rowAt(root, parentPath) ?: return null
        if (step.nodeIndex !in 0 until parentRow.size) return null
        return Selection.range(parentPath, step.nodeIndex, step.nodeIndex + 1)
    }

    private fun multiplicativeTermBounds(row: RowNode, start: Int, end: Int): Pair<Int, Int> {
        val analysis = RowAnalyzer.analyze(row)
        var depth = 0
        for (i in start until end) {
            val c = row.children[i]
            if (c.isLParen() && analysis.openToClose[i]?.let { it < end } == true) depth++
            else if (c.isRParen() && depth > 0) depth--
            else if (depth == 0 && c.isAdditiveOrRelationToken()) return start to end
        }
        var s = start
        var e = end
        while (s > 0) {
            val prev = row.children[s - 1]
            if (prev.isAdditiveOrRelationToken() || prev.isLParen()) break
            s = if (prev.isRParen()) {
                analysis.headGroupByClose[s - 1]?.headIdx ?: analysis.closeToOpen[s - 1] ?: break
            } else {
                s - 1
            }
        }
        while (e < row.size) {
            val next = row.children[e]
            if (next.isAdditiveOrRelationToken() || next.isRParen()) break
            e = when {
                next.isPrefixHead() -> analysis.headGroupByHead[e]?.fullEnd ?: (e + 1)
                next.isLParen() -> (analysis.openToClose[e] ?: break) + 1
                else -> e + 1
            }
        }
        return balanceParenRange(row, s, e)
    }

    private fun relationSideBounds(row: RowNode, start: Int, end: Int): Pair<Int, Int> {
        for (i in start until end) {
            if (row.children[i].isRelationToken()) return start to end
        }
        var s = start
        var e = end
        while (s > 0 && !row.children[s - 1].isRelationToken()) s--
        while (e < row.size && !row.children[e].isRelationToken()) e++
        return balanceParenRange(row, s, e)
    }

    private fun stopsTermLeft(node: MathNode): Boolean =
        node.isAdditiveOrRelationToken() ||
            (node is MathNode.Token && node.kind == TokenKind.OPERATOR && node.text !in MUL_OPS)

    private fun stopsTermRight(node: MathNode): Boolean =
        node.isAdditiveOrRelationToken() ||
            (node is MathNode.Token && node.kind == TokenKind.OPERATOR && node.text !in MUL_OPS)

    private val MUL_OPS = setOf("*", "×", "·")

    private fun isNumericToken(node: MathNode): Boolean =
        node is MathNode.Token && (node.kind == TokenKind.DIGIT || node.kind == TokenKind.DECIMAL)
}
