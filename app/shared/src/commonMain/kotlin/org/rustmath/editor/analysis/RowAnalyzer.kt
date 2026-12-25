package org.rustmath.editor.analysis

import org.rustmath.editor.model.IncompleteReason
import org.rustmath.editor.model.MathNode
import org.rustmath.editor.model.RowNode
import org.rustmath.editor.model.TokenKind
import org.rustmath.editor.model.isLParen
import org.rustmath.editor.model.isPostfixModifier
import org.rustmath.editor.model.isPrefixHead
import org.rustmath.editor.model.isRParen

data class RowSegment(
    val start: Int,
    val end: Int,
) {
    val isEmpty: Boolean get() = start >= end
}

/**
 * A matched or ghost-completed parenthesis pair within a single [RowSegment].
 * When [openIdx] is `-1`, a render-only ghost `(` sits at [segmentStart].
 * When [closeIdx] is `-1`, a render-only ghost `)` sits at [segmentEnd].
 */
data class ParenPair(
    val openIdx: Int,
    val closeIdx: Int,
    val segmentStart: Int,
    val segmentEnd: Int,
    val depth: Int,
) {
    val isRealPair: Boolean get() = openIdx >= 0 && closeIdx >= 0
    val hasGhostOpen: Boolean get() = openIdx < 0 && closeIdx >= 0
    val hasGhostClose: Boolean get() = openIdx >= 0 && closeIdx < 0
    val contentStart: Int get() = if (openIdx >= 0) openIdx + 1 else segmentStart
    val contentEnd: Int get() = if (closeIdx >= 0) closeIdx else segmentEnd
    val isEmptyGroup: Boolean get() = contentStart >= contentEnd
}

/**
 * Binding of a postfix modifier (`Sup`, `Sub`, or `TokenKind.POSTFIX`) at [nodeIdx]
 * to its preceding base span `[baseStart, baseEnd)`.
 */
data class PostfixBinding(
    val nodeIdx: Int,
    val baseStart: Int,
    val baseEnd: Int,
    val heightRefIdx: Int,
) {
    val hasBase: Boolean get() = baseStart >= 0 && baseEnd > baseStart
}

data class RowDiagnostic(
    val reason: IncompleteReason,
    val index: Int,
)

/**
 * Immutable cached analysis of one [RowNode], shared as the single source of truth by
 * rendering, protocol serialization, validation, selection, and editing operations.
 */
data class RowAnalysis(
    val segments: List<RowSegment>,
    val parenPairs: List<ParenPair>,
    val openToClose: Map<Int, Int>,
    val closeToOpen: Map<Int, Int>,
    val unclosedOpens: Set<Int>,
    val unmatchedCloses: Set<Int>,
    val ghostOpensAt: Map<Int, List<ParenPair>>,
    val ghostClosesAt: Map<Int, List<ParenPair>>,
    val headGroups: List<HeadGroup>,
    val headGroupByHead: Map<Int, HeadGroup>,
    val headGroupByOpen: Map<Int, HeadGroup>,
    val headGroupByClose: Map<Int, HeadGroup>,
    val forbiddenCaretIndices: Set<Int>,
    val boundVarsAtChild: Map<Int, Set<String>>,
    val postfixBindings: Map<Int, PostfixBinding>,
    val diagnostics: List<RowDiagnostic>,
) {
    fun segmentForCursor(cursorIndex: Int): RowSegment? =
        segments.firstOrNull { cursorIndex in it.start..it.end }

    fun hasUnclosedOpenBefore(cursorIndex: Int): Boolean {
        val seg = segmentForCursor(cursorIndex) ?: return false
        return unclosedOpens.any { it in seg.start until cursorIndex }
    }

    fun isOuterMatchedPair(start: Int, end: Int): Boolean =
        end - start >= 2 && openToClose[start] == end - 1

    fun pairForOpen(openIdx: Int): ParenPair? =
        parenPairs.firstOrNull { it.openIdx == openIdx }

    fun pairForClose(closeIdx: Int): ParenPair? =
        parenPairs.firstOrNull { it.closeIdx == closeIdx }

    fun validAnchorCount(rowSize: Int): Int =
        if (rowSize == 0) 1 else (rowSize + 1 - forbiddenCaretIndices.count { it in 0..rowSize })
}

object RowAnalyzer {
    fun analyze(row: RowNode): RowAnalysis {
        val cached = row.analysisCache as? RowAnalysis
        if (cached != null) return cached
        val computed = compute(row)
        row.analysisCache = computed
        return computed
    }

    /**
     * Single source of truth for whether a postfix modifier (`Sup`, `Sub`, `!`, `′`, `°`)
     * inserted at [index] inside [row] would bind to a valid preceding base.
     */
    fun hasValidBaseBefore(row: RowNode, index: Int): Boolean {
        if (index <= 0 || index > row.size) return false
        val analysis = analyze(row)
        val seg = analysis.segmentForCursor(index) ?: return false
        if (index <= seg.start) return false
        return resolveSinglePostfixBinding(
            children = row.children,
            idx = index,
            segStart = seg.start,
            closeToOpen = analysis.closeToOpen,
            headGroupByClose = analysis.headGroupByClose,
            priorBindings = analysis.postfixBindings,
        ).hasBase
    }

    private fun compute(row: RowNode): RowAnalysis {
        val children = row.children
        val segments = splitSegments(children)
        val rawPairs = mutableListOf<ParenPair>()
        val openToClose = linkedMapOf<Int, Int>()
        val closeToOpen = linkedMapOf<Int, Int>()
        val unclosedOpens = linkedSetOf<Int>()
        val unmatchedCloses = linkedSetOf<Int>()
        val ghostOpensAt = linkedMapOf<Int, List<ParenPair>>()
        val ghostClosesAt = linkedMapOf<Int, List<ParenPair>>()

        for (seg in segments) {
            analyzeSegmentParens(
                children, seg, rawPairs, openToClose, closeToOpen,
                unclosedOpens, unmatchedCloses, ghostOpensAt, ghostClosesAt,
            )
        }

        val sortedPairs = rawPairs.sortedWith(
            compareBy<ParenPair> { it.contentEnd - it.contentStart }
                .thenByDescending { it.depth }
                .thenBy { it.contentStart },
        )

        val heads = HeadGroupAnalyzer.analyze(children, segments, openToClose)
        val postfixBindings = computePostfixBindings(children, closeToOpen, heads.byClose, segments)
        val diagnostics = collectDiagnostics(children, segments, rawPairs, heads.groups, postfixBindings)

        return RowAnalysis(
            segments = segments,
            parenPairs = sortedPairs,
            openToClose = openToClose,
            closeToOpen = closeToOpen,
            unclosedOpens = unclosedOpens,
            unmatchedCloses = unmatchedCloses,
            ghostOpensAt = ghostOpensAt,
            ghostClosesAt = ghostClosesAt,
            headGroups = heads.groups,
            headGroupByHead = heads.byHead,
            headGroupByOpen = heads.byOpen,
            headGroupByClose = heads.byClose,
            forbiddenCaretIndices = heads.forbiddenCaretIndices,
            boundVarsAtChild = heads.boundVarsAtChild,
            postfixBindings = postfixBindings,
            diagnostics = diagnostics,
        )
    }

    private fun splitSegments(children: List<MathNode>): List<RowSegment> {
        val matchingClose = computeParenCloseMap(children)
        val out = mutableListOf<RowSegment>()
        var segStart = 0
        var parenDepth = 0
        val derivOpenIndices = ArrayDeque<Int>()
        for ((i, node) in children.withIndex()) {
            when {
                node.isLParen() -> {
                    parenDepth++
                    val prev = if (i > 0) children[i - 1] else null
                    val isProtectedCall = prev is MathNode.DerivHead ||
                        (prev is MathNode.FuncHead && prev.name in org.rustmath.editor.io.LatexAlgebraNormalizer.ALL_SPECIAL_WIRE_CALLS)
                    if (isProtectedCall) {
                        derivOpenIndices.addLast(i)
                    }
                }
                node.isRParen() -> {
                    if (parenDepth > 0) parenDepth--
                    if (derivOpenIndices.isNotEmpty() && matchingClose[derivOpenIndices.last()] == i) {
                        derivOpenIndices.removeLast()
                    }
                }
                node is MathNode.Token && node.kind == TokenKind.RELATION -> {
                    val insideClosedDeriv = derivOpenIndices.any { openIdx -> matchingClose[openIdx] >= 0 }
                    if (!insideClosedDeriv) {
                        out.add(RowSegment(segStart, i))
                        segStart = i + 1
                        parenDepth = 0
                        derivOpenIndices.clear()
                    }
                }
                node is MathNode.Token && node.kind == TokenKind.COMMA && parenDepth == 0 -> {
                    out.add(RowSegment(segStart, i))
                    segStart = i + 1
                }
            }
        }
        out.add(RowSegment(segStart, children.size))
        return out
    }

    private fun computeParenCloseMap(children: List<MathNode>): IntArray {
        // Maps each open paren index to its matching close paren index (-1 if unclosed).
        val closeOf = IntArray(children.size) { -1 }
        val stack = ArrayDeque<Int>()
        for ((i, node) in children.withIndex()) {
            when {
                node.isLParen() -> stack.addLast(i)
                node.isRParen() -> if (stack.isNotEmpty()) {
                    closeOf[stack.removeLast()] = i
                }
            }
        }
        return closeOf
    }

    private fun analyzeSegmentParens(
        children: List<MathNode>,
        seg: RowSegment,
        outPairs: MutableList<ParenPair>,
        openToClose: MutableMap<Int, Int>,
        closeToOpen: MutableMap<Int, Int>,
        unclosedOpens: MutableSet<Int>,
        unmatchedCloses: MutableSet<Int>,
        ghostOpensAt: MutableMap<Int, List<ParenPair>>,
        ghostClosesAt: MutableMap<Int, List<ParenPair>>,
    ) {
        val stack = ArrayDeque<Int>()
        val segGhostOpens = mutableListOf<ParenPair>()
        for (i in seg.start until seg.end) {
            val node = children[i]
            when {
                node.isLParen() -> stack.addLast(i)
                node.isRParen() -> {
                    if (stack.isNotEmpty()) {
                        val openIdx = stack.removeLast()
                        openToClose[openIdx] = i
                        closeToOpen[i] = openIdx
                        outPairs.add(ParenPair(openIdx, i, seg.start, seg.end, depth = stack.size))
                    } else {
                        unmatchedCloses.add(i)
                        val ghostPair = ParenPair(-1, i, seg.start, seg.end, depth = 0)
                        outPairs.add(ghostPair)
                        segGhostOpens.add(ghostPair)
                    }
                }
            }
        }
        if (segGhostOpens.isNotEmpty()) {
            ghostOpensAt[seg.start] = segGhostOpens.asReversed()
        }
        val segGhostCloses = mutableListOf<ParenPair>()
        while (stack.isNotEmpty()) {
            val openIdx = stack.removeLast()
            unclosedOpens.add(openIdx)
            val ghostPair = ParenPair(openIdx, -1, seg.start, seg.end, depth = stack.size)
            outPairs.add(ghostPair)
            segGhostCloses.add(ghostPair)
        }
        if (segGhostCloses.isNotEmpty()) {
            ghostClosesAt[seg.end] = segGhostCloses
        }
    }

    private fun computePostfixBindings(
        children: List<MathNode>,
        closeToOpen: Map<Int, Int>,
        headGroupByClose: Map<Int, HeadGroup>,
        segments: List<RowSegment>,
    ): Map<Int, PostfixBinding> {
        val bindings = linkedMapOf<Int, PostfixBinding>()
        for (seg in segments) {
            for (i in seg.start until seg.end) {
                if (!children[i].isPostfixModifier()) continue
                bindings[i] = resolveSinglePostfixBinding(children, i, seg.start, closeToOpen, headGroupByClose, bindings)
            }
        }
        return bindings
    }

    private fun resolveSinglePostfixBinding(
        children: List<MathNode>,
        idx: Int,
        segStart: Int,
        closeToOpen: Map<Int, Int>,
        headGroupByClose: Map<Int, HeadGroup>,
        priorBindings: Map<Int, PostfixBinding>,
    ): PostfixBinding {
        if (idx <= segStart) return PostfixBinding(idx, -1, -1, -1)
        val prev = children[idx - 1]
        if (prev is MathNode.Token && (
                prev.kind == TokenKind.OPERATOR ||
                    prev.kind == TokenKind.RELATION ||
                    prev.kind == TokenKind.COMMA ||
                    prev.kind == TokenKind.LPAREN
                )
        ) {
            return PostfixBinding(idx, -1, -1, -1)
        }
        // `DerivHead` / `LimitHead` / `SigmaHead` cannot take bare postfix scripts; `FuncHead` can (`log_2`, `sin^2`).
        if (prev.isPrefixHead() && prev !is MathNode.FuncHead) {
            return PostfixBinding(idx, -1, -1, -1)
        }
        if (prev is MathNode.Token && (prev.kind == TokenKind.DIGIT || prev.kind == TokenKind.DECIMAL)) {
            var start = idx - 1
            while (start > segStart) {
                val c = children[start - 1]
                if (c is MathNode.Token && (c.kind == TokenKind.DIGIT || c.kind == TokenKind.DECIMAL)) start-- else break
            }
            return PostfixBinding(idx, start, idx, heightRefIdx = idx - 1)
        }
        if (prev.isRParen()) {
            val headGroup = headGroupByClose[idx - 1]
            if (headGroup != null) {
                return if (headGroup.hasArg) {
                    PostfixBinding(idx, headGroup.headIdx, idx, heightRefIdx = idx - 1)
                } else {
                    PostfixBinding(idx, -1, -1, -1)
                }
            }
            val openIdx = closeToOpen[idx - 1]
            val contentStart = if (openIdx != null) openIdx + 1 else segStart
            if (contentStart >= idx - 1) return PostfixBinding(idx, -1, -1, -1)
            return PostfixBinding(idx, openIdx ?: segStart, idx, heightRefIdx = idx - 1)
        }
        if (prev.isPostfixModifier()) {
            val prior = priorBindings[idx - 1]
            if (prior == null || !prior.hasBase) return PostfixBinding(idx, -1, -1, -1)
            val ref = if (prev is MathNode.Sub) prior.heightRefIdx else idx - 1
            return PostfixBinding(idx, prior.baseStart, idx, heightRefIdx = ref)
        }
        return PostfixBinding(idx, idx - 1, idx, heightRefIdx = idx - 1)
    }

    private fun collectDiagnostics(
        children: List<MathNode>,
        segments: List<RowSegment>,
        pairs: List<ParenPair>,
        headGroups: List<HeadGroup>,
        postfixBindings: Map<Int, PostfixBinding>,
    ): List<RowDiagnostic> {
        val out = mutableListOf<RowDiagnostic>()
        for (pair in pairs) {
            if (pair.isEmptyGroup) {
                out.add(RowDiagnostic(IncompleteReason.EMPTY_GROUP, pair.contentStart))
            }
        }
        for (group in headGroups) {
            if (!group.hasExplicitParen && !group.hasArg) {
                out.add(RowDiagnostic(IncompleteReason.FUNC_NO_ARG, group.afterHeadModsIdx))
            }
        }
        for ((idx, binding) in postfixBindings) {
            if (!binding.hasBase) {
                out.add(RowDiagnostic(IncompleteReason.MISSING_BASE, idx))
            }
        }
        for (seg in segments) {
            if (seg.isEmpty) continue
            val last = children[seg.end - 1]
            if (last is MathNode.Token && last.kind == TokenKind.OPERATOR) {
                out.add(RowDiagnostic(IncompleteReason.TRAILING_OPERATOR, seg.end))
            }
            if (last is MathNode.Token && last.kind == TokenKind.VARIABLE && last.text == "_") {
                out.add(RowDiagnostic(IncompleteReason.EMPTY_SLOT, seg.end))
            }
            for (i in seg.start until seg.end) {
                val cur = children[i]
                val next = children.getOrNull(i + 1)
                if (cur is MathNode.Token && cur.kind == TokenKind.OPERATOR && next != null && next.isRParen()) {
                    out.add(RowDiagnostic(IncompleteReason.TRAILING_OPERATOR, i + 1))
                }
            }
        }
        val lastChild = children.lastOrNull()
        if (lastChild is MathNode.Token && lastChild.kind == TokenKind.RELATION) {
            out.add(RowDiagnostic(IncompleteReason.TRAILING_RELATION, children.size))
        }
        val firstChild = children.firstOrNull()
        if (firstChild is MathNode.Token && firstChild.kind == TokenKind.RELATION) {
            out.add(RowDiagnostic(IncompleteReason.TRAILING_RELATION, 0))
        }
        return out
    }
}
