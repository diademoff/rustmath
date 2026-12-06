package org.rustmath.editor.engine

import org.rustmath.editor.analysis.RowAnalyzer
import org.rustmath.editor.model.BinomKind
import org.rustmath.editor.model.EditorState
import org.rustmath.editor.model.LimitDirection
import org.rustmath.editor.model.MathNode
import org.rustmath.editor.model.RowNode
import org.rustmath.editor.model.Selection
import org.rustmath.editor.model.SlotPath
import org.rustmath.editor.model.TreeOps
import org.rustmath.editor.model.constToken
import org.rustmath.editor.model.digitToken
import org.rustmath.editor.model.isLParen
import org.rustmath.editor.model.lparenToken
import org.rustmath.editor.model.rparenToken
import org.rustmath.editor.model.varToken

/**
 * Structured multi-slot and prefix-head insertion operations: roots, abs, functions,
 * combinatorics, calculus heads (`d/dx`, `lim`, `Σ`), integrals, systems, and matrices.
 */
internal object TemplateInsertOps {
    fun insertRoot(state: EditorState, degree: RowNode?, focusDegree: Boolean): EditorState {
        val range = TreeOps.normalizeSelection(state.root, state.selection)
        val row = TreeOps.rowAt(state.root, range.path) ?: return state
        val inner = if (!range.isEmpty) RowNode(row.children.subList(range.start, range.end).toList()) else RowNode()
        val node = MathNode.Root(degree = degree, radicand = inner)
        val nextSel = when {
            focusDegree -> Selection.collapsed(range.path.child(range.start, 0), 0)
            !range.isEmpty -> Selection.collapsed(range.path, range.start + 1)
            else -> Selection.collapsed(range.path.child(range.start, 1), inner.size)
        }
        return InsertOps.replaceAndFocus(state, range.path, range.start, range.end, listOf(node)) { nextSel }
    }

    fun insertAbs(state: EditorState): EditorState {
        val range = TreeOps.normalizeSelection(state.root, state.selection)
        val row = TreeOps.rowAt(state.root, range.path) ?: return state
        val inner = if (!range.isEmpty) RowNode(row.children.subList(range.start, range.end).toList()) else RowNode()
        val node = MathNode.Abs(inner)
        val nextSel = if (!range.isEmpty) {
            Selection.collapsed(range.path, range.start + 1)
        } else {
            Selection.collapsed(range.path.child(range.start, 0), inner.size)
        }
        return InsertOps.replaceAndFocus(state, range.path, range.start, range.end, listOf(node)) { nextSel }
    }

    fun insertFunction(state: EditorState, name: String, argCount: Int): EditorState {
        val isCustomLog = name == "log" && argCount == 2
        val canonicalName = if (name == "log" && !isCustomLog) "log10" else name
        val headNodes = if (isCustomLog) {
            listOf(MathNode.FuncHead("log"), MathNode.Sub())
        } else {
            listOf(MathNode.FuncHead(canonicalName))
        }
        return insertPrefixHeadNodes(
            state = state,
            headNodes = headNodes,
            focusHeadSlot = if (isCustomLog) (1 to 0) else null,
        )
    }

    fun insertLog2(state: EditorState): EditorState =
        insertPrefixHeadNodes(
            state = state,
            headNodes = listOf(MathNode.FuncHead("log"), MathNode.Sub(RowNode(listOf(digitToken('2'))))),
            focusHeadSlot = null,
        )

    fun insertDerivative(state: EditorState): EditorState =
        insertPrefixHeadNodes(
            state = state,
            headNodes = listOf(MathNode.DerivHead(order = null, variable = RowNode(listOf(varToken("x"))))),
            focusHeadSlot = null,
        )

    fun insertNthDerivative(state: EditorState): EditorState =
        insertPrefixHeadNodes(
            state = state,
            headNodes = listOf(
                MathNode.DerivHead(
                    order = RowNode(listOf(digitToken('2'))),
                    variable = RowNode(listOf(varToken("x"))),
                ),
            ),
            focusHeadSlot = null,
        )

    fun insertLimit(state: EditorState, direction: LimitDirection): EditorState =
        insertPrefixHeadNodes(
            state = state,
            headNodes = listOf(
                MathNode.LimitHead(
                    variable = RowNode(listOf(varToken("x"))),
                    target = RowNode(),
                    direction = direction,
                ),
            ),
            focusHeadSlot = 0 to 1,
        )

    fun insertSigma(state: EditorState): EditorState =
        insertPrefixHeadNodes(
            state = state,
            headNodes = listOf(
                MathNode.SigmaHead(
                    variable = RowNode(listOf(varToken("k"))),
                    lower = RowNode(listOf(digitToken('1'))),
                    upper = RowNode(),
                ),
            ),
            focusHeadSlot = 0 to 2,
        )

    /**
     * Inserts a prefix head with fluid `(` (and ghost `)`), OR attaches the head directly before
     * an existing `(` without duplicating parens (enabling `ln(x²+1)` -> `log₂(x²+1)` in 4 actions).
     */
    private fun insertPrefixHeadNodes(
        state: EditorState,
        headNodes: List<MathNode>,
        focusHeadSlot: Pair<Int, Int>?,
    ): EditorState {
        val range = TreeOps.normalizeSelection(state.root, state.selection)
        val row = TreeOps.rowAt(state.root, range.path) ?: return state

        if (!range.isEmpty) {
            val slice = row.children.subList(range.start, range.end).toList()
            val alreadyGrouped = RowAnalyzer.analyze(row).isOuterMatchedPair(range.start, range.end)
            val inserted = if (alreadyGrouped) {
                headNodes + slice
            } else {
                headNodes + lparenToken() + slice + rparenToken()
            }
            val nextSel = if (focusHeadSlot != null) {
                val (offset, slotIdx) = focusHeadSlot
                Selection.collapsed(range.path.child(range.start + offset, slotIdx), 0)
            } else {
                Selection.collapsed(range.path, range.start + inserted.size)
            }
            return InsertOps.replaceAndFocus(state, range.path, range.start, range.end, inserted) { nextSel }
        }

        // Attach head directly before an existing `(` without inserting a second `(`.
        val attachesToExistingParen = row.children.getOrNull(range.start)?.isLParen() == true
        val inserted = if (attachesToExistingParen) headNodes else headNodes + lparenToken()
        val nextSel = if (focusHeadSlot != null) {
            val (offset, slotIdx) = focusHeadSlot
            Selection.collapsed(range.path.child(range.start + offset, slotIdx), 0)
        } else {
            // Land immediately inside `(` (whether newly created or existing).
            val insideParenIdx = range.start + headNodes.size + 1
            Selection.collapsed(range.path, insideParenIdx)
        }
        return InsertOps.replaceAndFocus(state, range.path, range.start, range.start, inserted) { nextSel }
    }

    fun insertBinom(state: EditorState, kind: BinomKind): EditorState {
        val range = TreeOps.normalizeSelection(state.root, state.selection)
        val row = TreeOps.rowAt(state.root, range.path) ?: return state
        val selected = if (!range.isEmpty) RowNode(row.children.subList(range.start, range.end).toList()) else RowNode()
        val node = MathNode.Binom(kind = kind, n = selected, k = RowNode())
        val focusSlot = if (selected.isEmpty) 0 else 1
        return InsertOps.replaceAndFocus(state, range.path, range.start, range.end, listOf(node)) {
            Selection.collapsed(range.path.child(range.start, focusSlot), 0)
        }
    }

    fun insertExpE(state: EditorState): EditorState {
        val range = TreeOps.normalizeSelection(state.root, state.selection)
        val row = TreeOps.rowAt(state.root, range.path) ?: return state
        val expRow = if (!range.isEmpty) RowNode(row.children.subList(range.start, range.end).toList()) else RowNode()
        val inserted = listOf(constToken("e"), MathNode.Sup(exp = expRow))
        val nextSel = if (!range.isEmpty) {
            Selection.collapsed(range.path, range.start + 2)
        } else {
            Selection.collapsed(range.path.child(range.start + 1, 0), 0)
        }
        return InsertOps.replaceAndFocus(state, range.path, range.start, range.end, inserted) { nextSel }
    }

    fun insertMatrix2x2(state: EditorState): EditorState {
        val range = TreeOps.normalizeSelection(state.root, state.selection)
        val mat = MathNode.MatrixNode()
        return InsertOps.replaceAndFocus(state, range.path, range.start, range.end, listOf(mat)) {
            Selection.collapsed(range.path.child(range.start, 0), 0)
        }
    }

    fun insertSystem(state: EditorState, rowCount: Int): EditorState {
        val count = rowCount.coerceIn(2, 4)
        val range = TreeOps.normalizeSelection(state.root, state.selection)
        val row = TreeOps.rowAt(state.root, range.path) ?: return state

        val firstRow = when {
            !range.isEmpty -> RowNode(row.children.subList(range.start, range.end).toList())
            range.path.isRoot && !row.isEmpty -> row
            else -> RowNode()
        }
        val sysRows = List(count) { idx -> if (idx == 0) firstRow else RowNode() }
        val sys = MathNode.SystemNode(sysRows)

        if (range.isEmpty && range.path.isRoot && !row.isEmpty) {
            return MathEditorEngine.mutate(state, RowNode(listOf(sys)), Selection.collapsed(SlotPath().child(0, 1), 0))
        }
        val targetSlot = if (firstRow.isEmpty) 0 else 1
        return InsertOps.replaceAndFocus(state, range.path, range.start, range.end, listOf(sys)) {
            Selection.collapsed(range.path.child(range.start, targetSlot), 0)
        }
    }

    fun insertIntegral(state: EditorState, definite: Boolean): EditorState {
        val range = TreeOps.normalizeSelection(state.root, state.selection)
        val row = TreeOps.rowAt(state.root, range.path) ?: return state
        val body = if (!range.isEmpty) RowNode(row.children.subList(range.start, range.end).toList()) else RowNode()
        val node = if (definite) {
            MathNode.IntegralNode(lower = RowNode(), upper = RowNode(), body = body)
        } else {
            MathNode.IntegralNode(body = body)
        }
        val focusSlot = if (definite) 0 else 2
        return InsertOps.replaceAndFocus(state, range.path, range.start, range.end, listOf(node)) {
            Selection.collapsed(range.path.child(range.start, focusSlot), if (definite) 0 else body.size)
        }
    }
}
