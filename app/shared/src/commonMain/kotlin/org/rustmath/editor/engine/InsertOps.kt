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
import org.rustmath.editor.model.UndoGroupKind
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
    fun insertToken(
        state: EditorState,
        token: MathNode.Token,
        undoGroup: UndoGroupKind = UndoGroupKind.NONE,
    ): EditorState {
        val range = TreeOps.normalizeSelection(state.root, state.selection)
        val newRoot = TreeOps.replaceRow(state.root, range.path) { row ->
            val list = row.children.toMutableList()
            list.subList(range.start, range.end).clear()
            list.add(range.start, token)
            RowNode(list.toList())
        }
        return MathEditorEngine.mutate(
            state,
            newRoot,
            Selection.collapsed(range.path, range.start + 1),
            undoGroup = if (range.isEmpty) undoGroup else UndoGroupKind.NONE,
        )
    }

    fun insertDecimal(state: EditorState): EditorState {
        val range = TreeOps.normalizeSelection(state.root, state.selection)
        val row = TreeOps.rowAt(state.root, range.path) ?: return state
        if (hasDecimalInAdjacentDigits(row, range.start, range.end)) return state
        return insertToken(state, MathNode.Token(TokenKind.DECIMAL, "."))
    }

    fun insertFraction(state: EditorState, linearOrigin: Boolean = false): EditorState {
        val exitCursor = if (linearOrigin) SmartInputOps.linearSlotExitCursor(state) else null
        val targetRange = if (exitCursor != null) {
            org.rustmath.editor.model.NormalizedRange(exitCursor.path, exitCursor.index, exitCursor.index)
        } else {
            TreeOps.normalizeSelection(state.root, state.selection)
        }
        val row = TreeOps.rowAt(state.root, targetRange.path) ?: return state

        if (!targetRange.isEmpty) {
            val selected = unwrapOuterMatchedParens(row, targetRange.start, targetRange.end)
            val frac = MathNode.Fraction(num = RowNode(selected), den = RowNode())
            val denPath = targetRange.path.child(targetRange.start, 1)
            return replaceAndFocus(
                state, targetRange.path, targetRange.start, targetRange.end, listOf(frac),
                linearSlotPath = if (linearOrigin) denPath else null,
            ) { Selection.collapsed(denPath, 0) }
        }

        val capturedBounds = SelectionOps.precedingTermBounds(row, targetRange.start)
        if (capturedBounds != null) {
            val (cStart, cEnd) = capturedBounds
            val captured = unwrapOuterMatchedParens(row, cStart, cEnd)
            val frac = MathNode.Fraction(num = RowNode(captured), den = RowNode())
            val denPath = targetRange.path.child(cStart, 1)
            return replaceAndFocus(
                state, targetRange.path, cStart, cEnd, listOf(frac),
                linearSlotPath = if (linearOrigin) denPath else null,
            ) { Selection.collapsed(denPath, 0) }
        }

        val frac = MathNode.Fraction()
        return replaceAndFocus(state, targetRange.path, targetRange.start, targetRange.start, listOf(frac)) {
            Selection.collapsed(targetRange.path.child(targetRange.start, 0), 0)
        }
    }

    fun insertMixedFraction(state: EditorState): EditorState {
        val range = TreeOps.normalizeSelection(state.root, state.selection)
        val row = TreeOps.rowAt(state.root, range.path) ?: return state
        if (!range.isEmpty) {
            val selected = unwrapOuterMatchedParens(row, range.start, range.end)
            val mixed = MathNode.MixedFraction(whole = RowNode(selected))
            return replaceAndFocus(state, range.path, range.start, range.end, listOf(mixed)) {
                Selection.collapsed(range.path.child(range.start, 1), 0)
            }
        }
        val capturedBounds = SelectionOps.precedingTermBounds(row, range.start)
        if (capturedBounds != null) {
            val (cStart, cEnd) = capturedBounds
            val captured = row.children.subList(cStart, cEnd).toList()
            if (captured.all { it is MathNode.Token && it.kind == TokenKind.DIGIT }) {
                val mixed = MathNode.MixedFraction(whole = RowNode(captured))
                return replaceAndFocus(state, range.path, cStart, cEnd, listOf(mixed)) {
                    Selection.collapsed(range.path.child(cStart, 1), 0)
                }
            }
        }
        val mixed = MathNode.MixedFraction()
        return replaceAndFocus(state, range.path, range.start, range.start, listOf(mixed)) {
            Selection.collapsed(range.path.child(range.start, 0), 0)
        }
    }

    fun insertSup(
        state: EditorState,
        presetExp: RowNode?,
        exitAfter: Boolean,
        linearOrigin: Boolean = false,
    ): EditorState {
        val range = TreeOps.normalizeSelection(state.root, state.selection)
        val row = TreeOps.rowAt(state.root, range.path) ?: return state
        val expRow = presetExp ?: RowNode()

        if (!range.isEmpty) {
            val slice = row.children.subList(range.start, range.end).toList()
            val needsWrap = needsParenWrapForPostfix(row, range.start, range.end)
            val sup = MathNode.Sup(exp = expRow)
            val inserted = if (needsWrap) listOf(lparenToken()) + slice + rparenToken() + sup else slice + sup
            val supIdx = range.start + inserted.lastIndex
            val expPath = range.path.child(supIdx, 0)
            val nextSel = if (exitAfter) {
                Selection.collapsed(range.path, supIdx + 1)
            } else {
                Selection.collapsed(expPath, expRow.size)
            }
            return replaceAndFocus(
                state, range.path, range.start, range.end, inserted,
                linearSlotPath = if (linearOrigin && !exitAfter) expPath else null,
            ) { nextSel }
        }

        val prev = if (range.start > 0) row.children[range.start - 1] else null
        if (prev is MathNode.Sup) {
            return handleSupAfterSup(state, range.path, range.start - 1, prev, presetExp, exitAfter, linearOrigin)
        }
        if (prev is MathNode.Fraction || prev is MathNode.MixedFraction || prev is MathNode.Root) {
            val sup = MathNode.Sup(exp = expRow)
            val inserted = listOf(lparenToken(), prev, rparenToken(), sup)
            val supIdx = range.start + 2
            val expPath = range.path.child(supIdx, 0)
            val nextSel = if (exitAfter) {
                Selection.collapsed(range.path, supIdx + 1)
            } else {
                Selection.collapsed(expPath, expRow.size)
            }
            return replaceAndFocus(
                state, range.path, range.start - 1, range.start, inserted,
                linearSlotPath = if (linearOrigin && !exitAfter) expPath else null,
            ) { nextSel }
        }

        val sup = MathNode.Sup(exp = expRow)
        val hasBase = RowAnalyzer.hasValidBaseBefore(row, range.start)
        val expPath = range.path.child(range.start, 0)
        val nextSel = when {
            !hasBase -> Selection.collapsed(range.path, range.start)
            exitAfter -> Selection.collapsed(range.path, range.start + 1)
            else -> Selection.collapsed(expPath, expRow.size)
        }
        val nextLinear = if (linearOrigin && hasBase && !exitAfter) expPath else null
        return replaceAndFocus(state, range.path, range.start, range.start, listOf(sup), linearSlotPath = nextLinear) { nextSel }
    }

    private fun handleSupAfterSup(
        state: EditorState,
        path: SlotPath,
        supIdx: Int,
        prev: MathNode.Sup,
        presetExp: RowNode?,
        exitAfter: Boolean,
        linearOrigin: Boolean,
    ): EditorState {
        if (prev.exp.isEmpty) {
            if (presetExp == null) {
                val expPath = path.child(supIdx, 0)
                val targetState = if (linearOrigin) state.copy(linearSlotPath = expPath) else state
                return MathEditorEngine.applySelectionWithBlurNorm(targetState, Selection.collapsed(expPath, 0))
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
            val nestedExpPath = expPath.child(nestedIdx, 0)
            val newRoot = TreeOps.replaceRow(state.root, expPath) { r ->
                RowNode(r.children + MathNode.Sup())
            }
            return MathEditorEngine.mutate(
                state,
                newRoot,
                Selection.collapsed(nestedExpPath, 0),
                linearSlotPath = if (linearOrigin) nestedExpPath else null,
            )
        }
        val sup = MathNode.Sup(exp = presetExp)
        return replaceAndFocus(state, path, supIdx + 1, supIdx + 1, listOf(sup)) {
            if (exitAfter) Selection.collapsed(path, supIdx + 2)
            else Selection.collapsed(path.child(supIdx + 1, 0), presetExp.size)
        }
    }

    fun insertSubscript(state: EditorState, linearOrigin: Boolean = false): EditorState {
        val range = TreeOps.normalizeSelection(state.root, state.selection)
        val row = TreeOps.rowAt(state.root, range.path) ?: return state
        if (!range.isEmpty) return state
        val prev = if (range.start > 0) row.children[range.start - 1] else null
        if (prev is MathNode.Sub) {
            val subPath = range.path.child(range.start - 1, 0)
            val targetState = if (linearOrigin) state.copy(linearSlotPath = subPath) else state
            return MathEditorEngine.applySelectionWithBlurNorm(
                targetState,
                Selection.collapsed(subPath, prev.sub.size),
            )
        }
        if (prev !is MathNode.Token || prev.kind != TokenKind.VARIABLE || prev.text == "_") return state
        val subPath = range.path.child(range.start, 0)
        return replaceAndFocus(
            state, range.path, range.start, range.start, listOf(MathNode.Sub()),
            linearSlotPath = if (linearOrigin) subPath else null,
        ) { Selection.collapsed(subPath, 0) }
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
            val closed = insertToken(state, rparenToken())
            if (state.linearSlotPath == cursor.path) {
                SmartInputOps.simplifyAndExitLinearParenGroupIfApplicable(closed, cursor.path)?.let { simplified ->
                    // Collapse the two-step close + unwrap into one clean undo step restoring `state`.
                    return MathEditorEngine.mutate(
                        state,
                        simplified.root,
                        simplified.selection,
                        linearSlotPath = null,
                    )
                }
            }
            return closed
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
        linearSlotPath: SlotPath? = state.linearSlotPath,
        selectionBuilder: () -> Selection,
    ): EditorState {
        val newRoot = TreeOps.replaceRow(state.root, path) { r ->
            val list = r.children.toMutableList()
            list.subList(start, end).clear()
            list.addAll(start, inserted)
            RowNode(list.toList())
        }
        return MathEditorEngine.mutate(state, newRoot, selectionBuilder(), linearSlotPath = linearSlotPath)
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
            return only is MathNode.Fraction || only is MathNode.MixedFraction || only is MathNode.Root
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
