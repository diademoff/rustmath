package org.rustmath.editor.engine

import org.rustmath.editor.analysis.RowAnalyzer
import org.rustmath.editor.model.Cursor
import org.rustmath.editor.model.EditorState
import org.rustmath.editor.model.MathNode
import org.rustmath.editor.model.RowNode
import org.rustmath.editor.model.Selection
import org.rustmath.editor.model.SlotPath
import org.rustmath.editor.model.TokenKind
import org.rustmath.editor.model.TreeOps
import org.rustmath.editor.model.digitToken
import org.rustmath.editor.model.isRParen
import org.rustmath.editor.model.lparenToken
import org.rustmath.editor.model.opToken
import org.rustmath.editor.model.postfixToken
import org.rustmath.editor.model.rparenToken

/**
 * Core inline insertion operations: tokens, decimals, fractions, postfix scripts (`Sup`/`Sub`/`!`/`′`/`°`),
 * fluid parentheses (with ancestor `)` climb-up), and selection wrapping.
 */
internal object InsertOps {
    fun insertToken(state: EditorState, token: MathNode.Token): EditorState {
        val range = TreeOps.normalizeSelection(state.root, state.selection)
        val newRoot = TreeOps.replaceRow(state.root, range.path) { row ->
            val list = row.children.toMutableList()
            list.subList(range.start, range.end).clear()
            list.add(range.start, token)
            RowNode(list.toList())
        }
        return MathEditorEngine.mutate(state, newRoot, Selection.collapsed(range.path, range.start + 1))
    }

    fun insertDecimal(state: EditorState): EditorState {
        val range = TreeOps.normalizeSelection(state.root, state.selection)
        val row = TreeOps.rowAt(state.root, range.path) ?: return state
        if (hasDecimalInAdjacentDigits(row, range.start, range.end)) return state
        return insertToken(state, MathNode.Token(TokenKind.DECIMAL, "."))
    }

    fun insertFraction(state: EditorState): EditorState {
        val range = TreeOps.normalizeSelection(state.root, state.selection)
        val row = TreeOps.rowAt(state.root, range.path) ?: return state

        if (!range.isEmpty) {
            val selected = unwrapOuterMatchedParens(row, range.start, range.end)
            val frac = MathNode.Fraction(num = RowNode(selected), den = RowNode())
            return replaceAndFocus(state, range.path, range.start, range.end, listOf(frac)) {
                Selection.collapsed(range.path.child(range.start, 1), 0)
            }
        }

        val capturedBounds = SelectionOps.precedingTermBounds(row, range.start)
        if (capturedBounds != null) {
            val (cStart, cEnd) = capturedBounds
            val captured = unwrapOuterMatchedParens(row, cStart, cEnd)
            val frac = MathNode.Fraction(num = RowNode(captured), den = RowNode())
            return replaceAndFocus(state, range.path, cStart, cEnd, listOf(frac)) {
                Selection.collapsed(range.path.child(cStart, 1), 0)
            }
        }

        val frac = MathNode.Fraction()
        return replaceAndFocus(state, range.path, range.start, range.start, listOf(frac)) {
            Selection.collapsed(range.path.child(range.start, 0), 0)
        }
    }

    fun insertSup(state: EditorState, presetExp: RowNode?, exitAfter: Boolean): EditorState {
        val range = TreeOps.normalizeSelection(state.root, state.selection)
        val row = TreeOps.rowAt(state.root, range.path) ?: return state
        val expRow = presetExp ?: RowNode()

        if (!range.isEmpty) {
            val slice = row.children.subList(range.start, range.end).toList()
            val needsWrap = needsParenWrapForPostfix(row, range.start, range.end)
            val sup = MathNode.Sup(exp = expRow)
            val inserted = if (needsWrap) listOf(lparenToken()) + slice + rparenToken() + sup else slice + sup
            val supIdx = range.start + inserted.lastIndex
            val nextSel = if (exitAfter) {
                Selection.collapsed(range.path, supIdx + 1)
            } else {
                Selection.collapsed(range.path.child(supIdx, 0), expRow.size)
            }
            return replaceAndFocus(state, range.path, range.start, range.end, inserted) { nextSel }
        }

        val prev = if (range.start > 0) row.children[range.start - 1] else null
        if (prev is MathNode.Sup) {
            return handleSupAfterSup(state, range.path, range.start - 1, prev, presetExp, exitAfter)
        }
        if (prev is MathNode.Fraction || prev is MathNode.Root) {
            val sup = MathNode.Sup(exp = expRow)
            val inserted = listOf(lparenToken(), prev, rparenToken(), sup)
            val supIdx = range.start + 2
            val nextSel = if (exitAfter) {
                Selection.collapsed(range.path, supIdx + 1)
            } else {
                Selection.collapsed(range.path.child(supIdx, 0), expRow.size)
            }
            return replaceAndFocus(state, range.path, range.start - 1, range.start, inserted) { nextSel }
        }

        val sup = MathNode.Sup(exp = expRow)
        val hasBase = RowAnalyzer.hasValidBaseBefore(row, range.start)
        val nextSel = when {
            !hasBase -> Selection.collapsed(range.path, range.start)
            exitAfter -> Selection.collapsed(range.path, range.start + 1)
            else -> Selection.collapsed(range.path.child(range.start, 0), expRow.size)
        }
        return replaceAndFocus(state, range.path, range.start, range.start, listOf(sup)) { nextSel }
    }

    private fun handleSupAfterSup(
        state: EditorState,
        path: SlotPath,
        supIdx: Int,
        prev: MathNode.Sup,
        presetExp: RowNode?,
        exitAfter: Boolean,
    ): EditorState {
        if (prev.exp.isEmpty) {
            if (presetExp == null) {
                return MathEditorEngine.applySelectionWithBlurNorm(state, Selection.collapsed(path.child(supIdx, 0), 0))
            }
            val newRoot = TreeOps.replaceRow(state.root, path.child(supIdx, 0)) { presetExp }
            val nextSel = if (exitAfter) {
                Selection.collapsed(path, supIdx + 1)
            } else {
                Selection.collapsed(path.child(supIdx, 0), presetExp.size)
            }
            return MathEditorEngine.mutate(state, newRoot, nextSel)
        }
        if (presetExp == null) {
            // Right-associative `^` right after `Sup`: `2^3|` + `^` enters `3^□` -> `2^(3^□)`.
            val expPath = path.child(supIdx, 0)
            val nestedIdx = prev.exp.size
            val newRoot = TreeOps.replaceRow(state.root, expPath) { r ->
                RowNode(r.children + MathNode.Sup())
            }
            return MathEditorEngine.mutate(state, newRoot, Selection.collapsed(expPath.child(nestedIdx, 0), 0))
        }
        val sup = MathNode.Sup(exp = presetExp)
        return replaceAndFocus(state, path, supIdx + 1, supIdx + 1, listOf(sup)) {
            if (exitAfter) Selection.collapsed(path, supIdx + 2)
            else Selection.collapsed(path.child(supIdx + 1, 0), presetExp.size)
        }
    }

    fun insertSubscript(state: EditorState): EditorState {
        val range = TreeOps.normalizeSelection(state.root, state.selection)
        val row = TreeOps.rowAt(state.root, range.path) ?: return state
        if (!range.isEmpty) return state
        val prev = if (range.start > 0) row.children[range.start - 1] else null
        if (prev is MathNode.Sub) {
            return MathEditorEngine.applySelectionWithBlurNorm(
                state,
                Selection.collapsed(range.path.child(range.start - 1, 0), prev.sub.size),
            )
        }
        if (prev !is MathNode.Token || prev.kind != TokenKind.VARIABLE || prev.text == "_") return state
        return replaceAndFocus(state, range.path, range.start, range.start, listOf(MathNode.Sub())) {
            Selection.collapsed(range.path.child(range.start, 0), 0)
        }
    }

    fun insertPostfix(state: EditorState, symbol: String): EditorState {
        val tokens = if (symbol == "″") listOf(postfixToken("′"), postfixToken("′")) else listOf(postfixToken(symbol))
        val range = TreeOps.normalizeSelection(state.root, state.selection)
        val row = TreeOps.rowAt(state.root, range.path) ?: return state
        if (!range.isEmpty) {
            val slice = row.children.subList(range.start, range.end).toList()
            val needsWrap = needsParenWrapForPostfix(row, range.start, range.end)
            val inserted = if (needsWrap) listOf(lparenToken()) + slice + rparenToken() + tokens else slice + tokens
            return replaceAndFocus(state, range.path, range.start, range.end, inserted) {
                Selection.collapsed(range.path, range.start + inserted.size)
            }
        }
        val hasBase = RowAnalyzer.hasValidBaseBefore(row, range.start)
        val nextCursor = if (hasBase) range.start + tokens.size else range.start
        return replaceAndFocus(state, range.path, range.start, range.start, tokens) {
            Selection.collapsed(range.path, nextCursor)
        }
    }

    fun insertPostfixFunction(state: EditorState, name: String): EditorState = when (name) {
        "factorial" -> insertPostfix(state, "!")
        "deg" -> insertPostfix(state, "°")
        "derivation_prime" -> insertPostfix(state, "′")
        "derivation2_prime" -> insertPostfix(state, "″")
        else -> error("Unsupported postfix function: $name")
    }

    fun insertParenOpen(state: EditorState): EditorState {
        val range = TreeOps.normalizeSelection(state.root, state.selection)
        val row = TreeOps.rowAt(state.root, range.path) ?: return state
        if (!range.isEmpty) {
            val slice = row.children.subList(range.start, range.end).toList()
            val wrapped = listOf(lparenToken()) + slice + rparenToken()
            return replaceAndFocus(state, range.path, range.start, range.end, wrapped) {
                Selection.collapsed(range.path, range.start + wrapped.size)
            }
        }
        return insertToken(state, lparenToken())
    }

    fun insertParenClose(state: EditorState): EditorState {
        val range = TreeOps.normalizeSelection(state.root, state.selection)
        val row = TreeOps.rowAt(state.root, range.path) ?: return state
        if (!range.isEmpty) {
            val slice = row.children.subList(range.start, range.end).toList()
            val wrapped = listOf(lparenToken()) + slice + rparenToken()
            return replaceAndFocus(state, range.path, range.start, range.end, wrapped) {
                Selection.collapsed(range.path, range.start + wrapped.size)
            }
        }
        val cursor = state.cursor
        val analysis = RowAnalyzer.analyze(row)
        if (analysis.hasUnclosedOpenBefore(cursor.index)) {
            return insertToken(state, rparenToken())
        }
        if (row.children.getOrNull(cursor.index)?.isRParen() == true) {
            return MathEditorEngine.applySelectionWithBlurNorm(state, Selection.collapsed(cursor.path, cursor.index + 1))
        }
        findAncestorUnclosedOpenTarget(state.root, cursor.path)?.let { target ->
            val targetRow = TreeOps.rowAt(state.root, target.path) ?: return state
            if (targetRow.children.getOrNull(target.index)?.isRParen() == true) {
                return MathEditorEngine.applySelectionWithBlurNorm(state, Selection.collapsed(target.path, target.index + 1))
            }
            return replaceAndFocus(state, target.path, target.index, target.index, listOf(rparenToken())) {
                Selection.collapsed(target.path, target.index + 1)
            }
        }
        val seg = analysis.segmentForCursor(cursor.index)
        if (seg != null && cursor.index > seg.start) {
            return insertToken(state, rparenToken())
        }
        return state
    }

    fun wrapSelectionOrCurrent(state: EditorState, kind: WrapKind): EditorState {
        val targetState = if (state.hasSelection) {
            state
        } else {
            state.copy(selection = SelectionOps.selectCurrentSlot(state.root, state.selection))
        }
        return when (kind) {
            WrapKind.FRACTION -> insertFraction(targetState)
            WrapKind.SQRT -> TemplateInsertOps.insertRoot(targetState, degree = null, focusDegree = false)
            WrapKind.CUBE_ROOT -> TemplateInsertOps.insertRoot(targetState, degree = RowNode(listOf(digitToken('3'))), focusDegree = false)
            WrapKind.NTH_ROOT -> TemplateInsertOps.insertRoot(targetState, degree = RowNode(), focusDegree = true)
            WrapKind.POWER -> insertSup(targetState, presetExp = null, exitAfter = false)
            WrapKind.SQUARE -> insertSup(targetState, presetExp = RowNode(listOf(digitToken('2'))), exitAfter = true)
            WrapKind.CUBE -> insertSup(targetState, presetExp = RowNode(listOf(digitToken('3'))), exitAfter = true)
            WrapKind.RECIPROCAL -> insertSup(targetState, presetExp = RowNode(listOf(opToken("−"), digitToken('1'))), exitAfter = true)
            WrapKind.PARENS -> insertParenOpen(targetState)
            WrapKind.ABS -> TemplateInsertOps.insertAbs(targetState)
            WrapKind.NEGATE -> wrapNegate(state, targetState)
            WrapKind.LN -> TemplateInsertOps.insertFunction(targetState, "ln", 1)
            WrapKind.LOG10 -> TemplateInsertOps.insertFunction(targetState, "log10", 1)
            WrapKind.LOG_BASE -> TemplateInsertOps.insertFunction(targetState, "log", 2)
            WrapKind.SIN -> TemplateInsertOps.insertFunction(targetState, "sin", 1)
            WrapKind.COS -> TemplateInsertOps.insertFunction(targetState, "cos", 1)
            WrapKind.TAN -> TemplateInsertOps.insertFunction(targetState, "tan", 1)
        }
    }

    internal fun replaceAndFocus(
        state: EditorState,
        path: SlotPath,
        start: Int,
        end: Int,
        inserted: List<MathNode>,
        selectionBuilder: () -> Selection,
    ): EditorState {
        val newRoot = TreeOps.replaceRow(state.root, path) { r ->
            val list = r.children.toMutableList()
            list.subList(start, end).clear()
            list.addAll(start, inserted)
            RowNode(list.toList())
        }
        return MathEditorEngine.mutate(state, newRoot, selectionBuilder())
    }

    private fun wrapNegate(originalState: EditorState, targetState: EditorState): EditorState {
        val range = TreeOps.normalizeSelection(targetState.root, targetState.selection)
        val row = TreeOps.rowAt(targetState.root, range.path) ?: return originalState
        val slice = row.children.subList(range.start, range.end).toList()
        val wrapped = if (slice.size > 1) {
            listOf(opToken("−"), lparenToken()) + slice + rparenToken()
        } else {
            listOf(opToken("−")) + slice
        }
        return replaceAndFocus(originalState, range.path, range.start, range.end, wrapped) {
            Selection.collapsed(range.path, range.start + 1)
        }
    }

    private fun findAncestorUnclosedOpenTarget(root: RowNode, startPath: SlotPath): Cursor? {
        var walk = startPath
        while (!walk.isRoot) {
            val step = walk.lastStep() ?: break
            val parentPath = walk.parent() ?: break
            val parentRow = TreeOps.rowAt(root, parentPath) ?: break
            if (RowAnalyzer.analyze(parentRow).hasUnclosedOpenBefore(step.nodeIndex + 1)) {
                return Cursor(parentPath, step.nodeIndex + 1)
            }
            walk = parentPath
        }
        return null
    }

    private fun unwrapOuterMatchedParens(row: RowNode, start: Int, end: Int): List<MathNode> =
        if (RowAnalyzer.analyze(row).isOuterMatchedPair(start, end)) {
            row.children.subList(start + 1, end - 1).toList()
        } else {
            row.children.subList(start, end).toList()
        }

    private fun needsParenWrapForPostfix(row: RowNode, start: Int, end: Int): Boolean {
        if (end - start == 1) {
            val only = row.children[start]
            return only is MathNode.Fraction || only is MathNode.Root
        }
        val slice = row.children.subList(start, end)
        if (slice.all { it is MathNode.Token && (it.kind == TokenKind.DIGIT || it.kind == TokenKind.DECIMAL) }) {
            return false
        }
        return !RowAnalyzer.analyze(row).isOuterMatchedPair(start, end)
    }

    private fun hasDecimalInAdjacentDigits(row: RowNode, leftEdge: Int, rightEdge: Int): Boolean {
        var i = leftEdge - 1
        while (i >= 0) {
            val t = row.children[i] as? MathNode.Token ?: break
            if (t.kind == TokenKind.DECIMAL) return true
            if (t.kind != TokenKind.DIGIT) break
            i--
        }
        var j = rightEdge
        while (j < row.size) {
            val t = row.children[j] as? MathNode.Token ?: break
            if (t.kind == TokenKind.DECIMAL) return true
            if (t.kind != TokenKind.DIGIT) break
            j++
        }
        return false
    }
}
