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
import org.rustmath.editor.model.opToken
import org.rustmath.editor.model.rparenToken

/**
 * Phase 5 smart input mechanics:
 * - Relation auto-exit (`=`, `<`, `≤`, `>`, `≥`, `≠`) to nearest allowed ancestor (root or `SystemNode` row).
 * - Two-sided smart operator and relation replacement (`2x|+3` + `−` -> `2x−|3`), preserving valid unary `−`.
 * - Ephemeral linear-origin slot exit (`^`, `/`, `_` typed on physical keyboard) on delimiters & `Space`.
 */
internal object SmartInputOps {
    private val MUL_DIV_OPS = setOf("·", "×", "÷")
    private val BINARY_OPS = setOf("+", "−", "·", "×", "÷")

    fun insertOperator(state: EditorState, symbol: String): EditorState {
        val range = TreeOps.normalizeSelection(state.root, state.selection)
        if (!range.isEmpty) {
            return InsertOps.insertToken(state.copy(linearSlotPath = null), opToken(symbol))
        }
        val targetCursor = linearSlotExitCursor(state) ?: state.cursor
        val exitedLinear = targetCursor != state.cursor
        val nextLinear = if (exitedLinear) null else state.linearSlotPath
        val row = TreeOps.rowAt(state.root, targetCursor.path) ?: return state
        val idx = targetCursor.index
        val prev = row.children.getOrNull(idx - 1) as? MathNode.Token
        val prevPrev = row.children.getOrNull(idx - 2) as? MathNode.Token
        val next = row.children.getOrNull(idx) as? MathNode.Token

        // 1. Check left token: replace binary operator or handle unary minus cleanly.
        if (prev != null && prev.kind == TokenKind.OPERATOR && prev.text in BINARY_OPS) {
            val prevIsUnaryMinus = prev.text == "−" && isUnaryMinusContext(prevPrev)
            if (prevIsUnaryMinus) {
                return when (symbol) {
                    "−" -> state
                    "+" -> if (prevPrev == null || prevPrev.kind == TokenKind.LPAREN ||
                        prevPrev.kind == TokenKind.RELATION || prevPrev.kind == TokenKind.COMMA
                    ) {
                        replaceSingleToken(state, targetCursor.path, idx - 1, replacement = null, linearSlotPath = nextLinear)
                    } else {
                        state
                    }

                    else -> state
                }
            }
            if (symbol == "−" && prev.text in MUL_DIV_OPS) {
                return insertAtCursor(state, targetCursor, opToken("−"), linearSlotPath = nextLinear)
            }
            return replaceSingleToken(state, targetCursor.path, idx - 1, opToken(symbol), linearSlotPath = nextLinear)
        }

        // 2. Check right token: avoid creating `−+` / `+−` when editing before an existing binary operator.
        if (next != null && next.kind == TokenKind.OPERATOR && next.text in BINARY_OPS) {
            val leftAllowsUnary = prev == null || prev.kind == TokenKind.LPAREN ||
                prev.kind == TokenKind.RELATION || prev.kind == TokenKind.COMMA
            if (!leftAllowsUnary) {
                return replaceSingleToken(state, targetCursor.path, idx, opToken(symbol), linearSlotPath = nextLinear)
            }
        }

        return insertAtCursor(state, targetCursor, opToken(symbol), linearSlotPath = nextLinear)
    }

    fun insertRelation(state: EditorState, symbol: String): EditorState {
        val range = TreeOps.normalizeSelection(state.root, state.selection)
        if (!range.isEmpty) {
            return InsertOps.insertToken(state.copy(linearSlotPath = null), MathNode.Token(TokenKind.RELATION, symbol))
        }

        // Relation auto-exit: compute target cursor directly on `state.root` so `mutate(state, ...)`
        // records the true pre-blur-normalization root in a single atomic undo step.
        val targetCursor = findRelationExitCursor(state.root, range.path) ?: state.cursor
        val row = TreeOps.rowAt(state.root, targetCursor.path) ?: return state
        val prev = row.children.getOrNull(targetCursor.index - 1) as? MathNode.Token
        if (prev != null && prev.kind == TokenKind.RELATION) {
            return replaceSingleToken(
                state,
                targetCursor.path,
                targetCursor.index - 1,
                MathNode.Token(TokenKind.RELATION, symbol),
                linearSlotPath = null,
            )
        }
        val next = row.children.getOrNull(targetCursor.index) as? MathNode.Token
        if (next != null && next.kind == TokenKind.RELATION) {
            return replaceSingleToken(
                state,
                targetCursor.path,
                targetCursor.index,
                MathNode.Token(TokenKind.RELATION, symbol),
                linearSlotPath = null,
            )
        }
        return insertAtCursor(state, targetCursor, MathNode.Token(TokenKind.RELATION, symbol), linearSlotPath = null)
    }

    fun insertComma(state: EditorState): EditorState {
        val range = TreeOps.normalizeSelection(state.root, state.selection)
        if (!range.isEmpty) {
            return InsertOps.insertToken(state.copy(linearSlotPath = null), MathNode.Token(TokenKind.COMMA, ","))
        }
        val targetCursor = linearSlotExitCursor(state) ?: state.cursor
        val nextLinear = if (targetCursor != state.cursor) null else state.linearSlotPath
        return insertAtCursor(state, targetCursor, MathNode.Token(TokenKind.COMMA, ","), linearSlotPath = nextLinear)
    }

    fun handleSpaceKey(state: EditorState): EditorState {
        if (state.hasSelection) return state
        val cursor = state.cursor
        val exitCursor = linearSlotExitCursor(state)
        if (exitCursor != null) {
            return MathEditorEngine.applySelectionWithBlurNorm(
                state.copy(linearSlotPath = null),
                Selection.collapsed(exitCursor),
            )
        }
        // Outside linear slots, Space also exits a ghost-closed group cleanly if at segment end.
        if (NavigationOps.shouldMaterializeGhostCloseOnRight(state.root, cursor)) {
            return InsertOps.insertToken(state, rparenToken())
        }
        return state
    }

    /**
     * Returns the parent exit cursor if caret stands in a non-empty linear-origin slot (`^`, `/`, `_`)
     * with at least one non-operator operand and outside unclosed `(`, or null otherwise.
     */
    fun linearSlotExitCursor(state: EditorState): Cursor? {
        val linearPath = state.linearSlotPath ?: return null
        if (state.hasSelection) return null
        val cursor = state.cursor
        if (cursor.path != linearPath) return null
        val row = TreeOps.rowAt(state.root, linearPath) ?: return null
        val hasOperand = row.children.any { it !is MathNode.Token || it.kind != TokenKind.OPERATOR }
        if (!hasOperand) return null
        if (RowAnalyzer.analyze(row).hasUnclosedOpenBefore(cursor.index)) return null
        val step = linearPath.lastStep() ?: return null
        val parentPath = linearPath.parent() ?: return null
        return Cursor(parentPath, step.nodeIndex + 1)
    }

    /**
     * If a linear `Sup.exp` or `Frac.den` was just closed by `)` so outer parens wrap the entire slot
     * (e.g. `x^(n+1)` or `1/(x+1)`), strips those redundant outer parens and exits the linear container.
     */
    fun simplifyAndExitLinearParenGroupIfApplicable(state: EditorState, slotPath: SlotPath): EditorState? {
        if (state.linearSlotPath != slotPath) return null
        val step = slotPath.lastStep() ?: return null
        val parentPath = slotPath.parent() ?: return null
        val parentRow = TreeOps.rowAt(state.root, parentPath) ?: return null
        val container = parentRow.children.getOrNull(step.nodeIndex) ?: return null
        val isLinearGroupedSlot = (container is MathNode.Sup && step.slotIndex == 0) ||
            (container is MathNode.Fraction && step.slotIndex == 1) ||
            (container is MathNode.MixedFraction && step.slotIndex == 2)
        if (!isLinearGroupedSlot) return null

        val slotRow = TreeOps.rowAt(state.root, slotPath) ?: return null
        if (slotRow.size < 3 || !RowAnalyzer.analyze(slotRow).isOuterMatchedPair(0, slotRow.size)) return null

        val unwrapped = RowNode(slotRow.children.subList(1, slotRow.size - 1).toList())
        val newRoot = TreeOps.replaceRow(state.root, slotPath) { unwrapped }
        return MathEditorEngine.mutate(
            state.copy(linearSlotPath = null),
            newRoot,
            Selection.collapsed(parentPath, step.nodeIndex + 1),
        )
    }

    private fun findRelationExitCursor(root: RowNode, startPath: SlotPath): Cursor? {
        if (isRelationAllowedPath(root, startPath)) return null
        var walk = startPath
        while (!walk.isRoot) {
            val step = walk.lastStep() ?: break
            val parentPath = walk.parent() ?: break
            if (isRelationAllowedPath(root, parentPath)) {
                return Cursor(parentPath, step.nodeIndex + 1)
            }
            walk = parentPath
        }
        return null
    }

    internal fun isRelationAllowedPath(root: RowNode, path: SlotPath): Boolean {
        if (path.isRoot) return true
        val step = path.lastStep() ?: return true
        val parentPath = path.parent() ?: return true
        val parentRow = TreeOps.rowAt(root, parentPath) ?: return false
        return parentRow.children.getOrNull(step.nodeIndex) is MathNode.SystemNode
    }

    private fun isUnaryMinusContext(prevPrev: MathNode.Token?): Boolean =
        prevPrev == null ||
            prevPrev.kind == TokenKind.OPERATOR ||
            prevPrev.kind == TokenKind.RELATION ||
            prevPrev.kind == TokenKind.LPAREN ||
            prevPrev.kind == TokenKind.COMMA

    private fun insertAtCursor(
        state: EditorState,
        target: Cursor,
        token: MathNode.Token,
        linearSlotPath: SlotPath?,
    ): EditorState {
        val newRoot = TreeOps.replaceRow(state.root, target.path) { r ->
            val list = r.children.toMutableList()
            list.add(target.index, token)
            RowNode(list.toList())
        }
        return MathEditorEngine.mutate(
            state,
            newRoot,
            Selection.collapsed(target.path, target.index + 1),
            linearSlotPath = linearSlotPath,
        )
    }

    private fun replaceSingleToken(
        state: EditorState,
        path: SlotPath,
        tokenIndex: Int,
        replacement: MathNode.Token?,
        linearSlotPath: SlotPath?,
    ): EditorState {
        val newRoot = TreeOps.replaceRow(state.root, path) { r ->
            val list = r.children.toMutableList()
            if (replacement == null) {
                list.removeAt(tokenIndex)
            } else {
                list[tokenIndex] = replacement
            }
            RowNode(list.toList())
        }
        val nextCursorIdx = if (replacement == null) tokenIndex else tokenIndex + 1
        return MathEditorEngine.mutate(
            state,
            newRoot,
            Selection.collapsed(path, nextCursorIdx),
            linearSlotPath = linearSlotPath,
        )
    }
}
