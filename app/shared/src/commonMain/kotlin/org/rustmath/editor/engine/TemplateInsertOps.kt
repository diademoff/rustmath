package org.rustmath.editor.engine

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
import org.rustmath.editor.model.varToken

/**
 * Structured multi-slot template insertion operations: roots, abs, functions, combinatorics,
 * calculus operators, systems, and matrices.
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
        val range = TreeOps.normalizeSelection(state.root, state.selection)
        val row = TreeOps.rowAt(state.root, range.path) ?: return state
        val selected = if (!range.isEmpty) RowNode(row.children.subList(range.start, range.end).toList()) else RowNode()
        val isCustomLog = name == "log" && argCount == 2
        val args = if (isCustomLog) {
            listOf(RowNode(), selected)
        } else {
            List(argCount.coerceAtLeast(1)) { idx -> if (idx == 0) selected else RowNode() }
        }
        val node = MathNode.FuncCall(name, args)
        val focusSlot = when {
            isCustomLog -> 0
            !range.isEmpty && argCount > 1 -> 1
            else -> 0
        }
        val nextSel = if (!range.isEmpty && argCount == 1) {
            Selection.collapsed(range.path, range.start + 1)
        } else {
            Selection.collapsed(range.path.child(range.start, focusSlot), 0)
        }
        return InsertOps.replaceAndFocus(state, range.path, range.start, range.end, listOf(node)) { nextSel }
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

    fun insertLog2(state: EditorState): EditorState {
        val range = TreeOps.normalizeSelection(state.root, state.selection)
        val row = TreeOps.rowAt(state.root, range.path) ?: return state
        val argRow = if (!range.isEmpty) RowNode(row.children.subList(range.start, range.end).toList()) else RowNode()
        val node = MathNode.FuncCall("log", listOf(RowNode(listOf(digitToken('2'))), argRow))
        val nextSel = if (!range.isEmpty) {
            Selection.collapsed(range.path, range.start + 1)
        } else {
            Selection.collapsed(range.path.child(range.start, 1), 0)
        }
        return InsertOps.replaceAndFocus(state, range.path, range.start, range.end, listOf(node)) { nextSel }
    }

    fun insertNthDerivative(state: EditorState): EditorState {
        val range = TreeOps.normalizeSelection(state.root, state.selection)
        val row = TreeOps.rowAt(state.root, range.path) ?: return state
        val body = if (!range.isEmpty) RowNode(row.children.subList(range.start, range.end).toList()) else RowNode()
        val node = MathNode.FuncCall(
            "nderivation_diff",
            listOf(RowNode(listOf(varToken("x"))), RowNode(listOf(digitToken('2'))), body),
        )
        return InsertOps.replaceAndFocus(state, range.path, range.start, range.end, listOf(node)) {
            Selection.collapsed(range.path.child(range.start, 2), body.size)
        }
    }

    fun insertSigma(state: EditorState): EditorState {
        val range = TreeOps.normalizeSelection(state.root, state.selection)
        val row = TreeOps.rowAt(state.root, range.path) ?: return state
        val body = if (!range.isEmpty) RowNode(row.children.subList(range.start, range.end).toList()) else RowNode()
        val node = MathNode.FuncCall(
            "sigma_def",
            listOf(RowNode(listOf(varToken("k"))), RowNode(listOf(digitToken('1'))), RowNode(), body),
        )
        return InsertOps.replaceAndFocus(state, range.path, range.start, range.end, listOf(node)) {
            Selection.collapsed(range.path.child(range.start, 2), 0)
        }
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

    fun insertDerivative(state: EditorState): EditorState {
        val range = TreeOps.normalizeSelection(state.root, state.selection)
        val row = TreeOps.rowAt(state.root, range.path) ?: return state
        val body = if (!range.isEmpty) RowNode(row.children.subList(range.start, range.end).toList()) else RowNode()
        val node = MathNode.DerivNode(body = body, variable = RowNode(listOf(varToken("x"))))
        return InsertOps.replaceAndFocus(state, range.path, range.start, range.end, listOf(node)) {
            Selection.collapsed(range.path.child(range.start, 1), body.size)
        }
    }

    fun insertLimit(state: EditorState, direction: LimitDirection): EditorState {
        val range = TreeOps.normalizeSelection(state.root, state.selection)
        val row = TreeOps.rowAt(state.root, range.path) ?: return state
        val body = if (!range.isEmpty) RowNode(row.children.subList(range.start, range.end).toList()) else RowNode()
        val node = MathNode.LimitNode(
            variable = RowNode(listOf(varToken("x"))),
            target = RowNode(),
            body = body,
            direction = direction,
        )
        return InsertOps.replaceAndFocus(state, range.path, range.start, range.end, listOf(node)) {
            Selection.collapsed(range.path.child(range.start, 1), 0)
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
