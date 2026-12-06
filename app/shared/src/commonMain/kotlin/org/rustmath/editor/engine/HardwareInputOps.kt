package org.rustmath.editor.engine

import org.rustmath.editor.analysis.RowAnalyzer
import org.rustmath.editor.model.EditorState
import org.rustmath.editor.model.LimitDirection
import org.rustmath.editor.model.MathNode
import org.rustmath.editor.model.RowNode
import org.rustmath.editor.model.Selection
import org.rustmath.editor.model.TokenKind
import org.rustmath.editor.model.TreeOps
import org.rustmath.editor.model.UndoGroupKind
import org.rustmath.editor.model.constToken
import org.rustmath.editor.model.lparenToken
import org.rustmath.editor.model.varToken

/**
 * Pure engine handler for physical keyboard typing:
 * - Linear-origin slots (`^`, `/`, `_`), `Space` exit, and two-char relations (`<=`, `>=`, `!=`).
 * - Collision-free auto-name conversion (`sin`, `cos`, `tan`, `cot`, `ln`, `log`, `sqrt`, `pi`,
 *   `theta`, `lim`, `int`, `tg`, `ctg`, `lg`, `arcsin`..`arcctg`, plus `sin` + `h` -> `sinh`).
 */
internal object HardwareInputOps {
    fun handleChar(state: EditorState, ch: Char): EditorState = when {
        ch.isDigit() -> InsertOps.insertToken(
            state,
            MathNode.Token(TokenKind.DIGIT, ch.toString()),
            undoGroup = UndoGroupKind.DIGIT_RUN,
        )
        ch == '.' -> InsertOps.insertDecimal(state)
        ch == ',' -> SmartInputOps.insertComma(state)
        ch == '+' -> SmartInputOps.insertOperator(state, "+")
        ch == '-' || ch == '−' -> SmartInputOps.insertOperator(state, "−")
        ch == '*' || ch == '·' || ch == '×' -> SmartInputOps.insertOperator(state, "·")
        ch == '÷' -> SmartInputOps.insertOperator(state, "÷")
        ch == '/' -> InsertOps.insertFraction(state, linearOrigin = true)
        ch == '^' -> InsertOps.insertSup(state, presetExp = null, exitAfter = false, linearOrigin = true)
        ch == '_' -> InsertOps.insertSubscript(state, linearOrigin = true)
        ch == '(' -> handleHardwareOpenParen(state)
        ch == ')' -> handleHardwareCloseParen(state)
        ch == '|' -> TemplateInsertOps.insertAbs(state)
        ch == '!' -> InsertOps.insertPostfix(state, "!")
        ch == '°' -> InsertOps.insertPostfix(state, "°")
        ch == '\'' || ch == '′' -> InsertOps.insertPostfix(state, "′")
        ch == '″' -> InsertOps.insertPostfix(state, "″")
        ch == 'π' -> InsertOps.insertToken(state, constToken("π"))
        ch == '∞' -> InsertOps.insertToken(state, constToken("∞"))
        ch == '=' -> handleHardwareEquals(state)
        ch == '<' -> SmartInputOps.insertRelation(state, "<")
        ch == '>' -> SmartInputOps.insertRelation(state, ">")
        ch == '≤' -> SmartInputOps.insertRelation(state, "≤")
        ch == '≥' -> SmartInputOps.insertRelation(state, "≥")
        ch == '≠' -> SmartInputOps.insertRelation(state, "≠")
        ch == ' ' -> SmartInputOps.handleSpaceKey(state)
        isSupportedLetter(ch) -> handleHardwareLetter(state, ch)
        else -> state
    }

    fun isSupportedLetter(ch: Char): Boolean =
        ch in 'a'..'z' || ch in 'A'..'Z' || ch in '\u0391'..'\u03A9' || ch in '\u03B1'..'\u03C9'

    private fun handleHardwareOpenParen(state: EditorState): EditorState {
        // After auto-converting `sin` -> `sin(|` or `sqrt` -> `√(|)`, swallow the user's immediate `(`
        // so `sin(x)` and `sqrt(x+1)` never produce double parens; a 2nd `(` inserts normally.
        if (state.swallowNextOpenParen && !state.hasSelection) {
            val cur = state.cursor
            val parentStep = cur.path.lastStep()
            val parentPath = cur.path.parent()
            val parentNode = if (parentStep != null && parentPath != null) {
                TreeOps.rowAt(state.root, parentPath)?.children?.getOrNull(parentStep.nodeIndex)
            } else {
                null
            }
            val exitSlot = if (parentNode is MathNode.Root && parentStep?.slotIndex == 1) cur.path else null
            return MathEditorEngine.applySelectionWithBlurNorm(
                state,
                state.selection,
                swallowNextOpenParen = false,
                hardwareParenExitPath = exitSlot,
            )
        }
        return InsertOps.insertParenOpen(state)
    }

    private fun handleHardwareCloseParen(state: EditorState): EditorState {
        if (!state.hasSelection) {
            val exitPath = state.hardwareParenExitPath
            val cur = state.cursor
            if (exitPath != null && exitPath.isPrefixOf(cur.path)) {
                val curRow = TreeOps.rowAt(state.root, cur.path)
                val hasLocalOpen = curRow != null && RowAnalyzer.analyze(curRow).hasUnclosedOpenBefore(cur.index)
                if (!hasLocalOpen) {
                    val exitRow = TreeOps.rowAt(state.root, exitPath)
                    val hasExitOpen = exitRow != null && RowAnalyzer.analyze(exitRow).hasUnclosedOpenBefore(exitRow.size)
                    if (!hasExitOpen) {
                        val step = exitPath.lastStep()
                        val parentPath = exitPath.parent()
                        if (step != null && parentPath != null) {
                            return MathEditorEngine.applySelectionWithBlurNorm(
                                state.copy(linearSlotPath = null),
                                Selection.collapsed(parentPath, step.nodeIndex + 1),
                                hardwareParenExitPath = null,
                            )
                        }
                    }
                }
            }
        }
        return InsertOps.insertParenClose(state)
    }

    private fun handleHardwareEquals(state: EditorState): EditorState {
        if (!state.hasSelection) {
            val cur = state.cursor
            if (SmartInputOps.isRelationAllowedPath(state.root, cur.path)) {
                val row = TreeOps.rowAt(state.root, cur.path)
                val prev = if (row != null && cur.index > 0) row.children[cur.index - 1] as? MathNode.Token else null
                if (prev != null) {
                    val combined = when {
                        prev.kind == TokenKind.RELATION && prev.text == "<" -> "≤"
                        prev.kind == TokenKind.RELATION && prev.text == ">" -> "≥"
                        prev.kind == TokenKind.POSTFIX && prev.text == "!" -> "≠"
                        else -> null
                    }
                    if (combined != null) {
                        val newRoot = TreeOps.replaceRow(state.root, cur.path) { r ->
                            val list = r.children.toMutableList()
                            list[cur.index - 1] = MathNode.Token(TokenKind.RELATION, combined)
                            RowNode(list.toList())
                        }
                        return MathEditorEngine.mutate(state.copy(linearSlotPath = null), newRoot, Selection.collapsed(cur.path, cur.index))
                    }
                }
            }
        }
        return SmartInputOps.insertRelation(state, "=")
    }

    private fun handleHardwareLetter(state: EditorState, ch: Char): EditorState {
        // Hyperbolic upgrade: typing `h` immediately inside empty `sin(|`, `cos(|`, `tan(|`, `cot(|` -> `sinh(|`...
        if (ch == 'h' && !state.hasSelection) {
            tryUpgradeEmptyTrigToHyperbolic(state)?.let { return it }
        }
        val inserted = InsertOps.insertToken(state, varToken(ch.toString()), undoGroup = UndoGroupKind.LETTER_RUN)
        if (ch !in 'a'..'z') return inserted
        // Pass original `state` so auto-name conversion stays a single atomic undo step.
        return tryAutoConvertTrailingName(originalState = state, afterCharState = inserted) ?: inserted
    }

    private fun tryUpgradeEmptyTrigToHyperbolic(state: EditorState): EditorState? {
        val cur = state.cursor
        val row = TreeOps.rowAt(state.root, cur.path) ?: return null
        if (cur.index < 2) return null
        val analysis = RowAnalyzer.analyze(row)
        val group = analysis.headGroupByOpen[cur.index - 1] ?: return null
        val head = row.children[group.headIdx] as? MathNode.FuncHead ?: return null
        val hyp = HYPERBOLIC_UPGRADE[head.name] ?: return null
        val pair = analysis.pairForOpen(group.openParenIdx) ?: return null
        if (!pair.isEmptyGroup) return null
        val newRoot = TreeOps.replaceRow(state.root, cur.path) { r ->
            val list = r.children.toMutableList()
            list[group.headIdx] = MathNode.FuncHead(hyp)
            RowNode(list.toList())
        }
        return MathEditorEngine.mutate(state, newRoot, state.selection, swallowNextOpenParen = true)
    }

    private fun tryAutoConvertTrailingName(
        originalState: EditorState,
        afterCharState: EditorState,
    ): EditorState? {
        val cur = afterCharState.cursor
        val row = TreeOps.rowAt(afterCharState.root, cur.path) ?: return null
        var runStart = cur.index
        while (runStart > 0) {
            val tok = row.children[runStart - 1] as? MathNode.Token ?: break
            if (tok.kind != TokenKind.VARIABLE || tok.text.length != 1 || tok.text[0] !in 'a'..'z') break
            runStart--
        }
        val runLen = cur.index - runStart
        if (runLen < 2) return null
        val sb = StringBuilder(runLen)
        for (i in runStart until cur.index) {
            sb.append((row.children[i] as MathNode.Token).text)
        }
        val run = sb.toString()

        // Match longest keyword suffix first (`arcsin` > `sin`, `arcctg` > `ctg` > `tg`, `asin` > `sin`).
        for (entry in ORDERED_KEYWORDS) {
            if (run.endsWith(entry.word)) {
                val matchStart = cur.index - entry.word.length
                return applyKeywordReplacement(originalState, afterCharState.root, cur.path, matchStart, cur.index, entry)
            }
        }
        return null
    }

    private fun applyKeywordReplacement(
        originalState: EditorState,
        workingRoot: RowNode,
        path: org.rustmath.editor.model.SlotPath,
        start: Int,
        end: Int,
        entry: KeywordSpec,
    ): EditorState {
        val row = TreeOps.rowAt(workingRoot, path) ?: return originalState
        var attachedExistingParen = false
        val (nodes, nextSel) = when (entry.kind) {
            KeywordKind.FUNC -> {
                val attachesParen = row.children.getOrNull(end)?.let { it is MathNode.Token && it.kind == TokenKind.LPAREN } == true
                attachedExistingParen = attachesParen
                val insertedNodes = if (attachesParen) {
                    listOf(MathNode.FuncHead(entry.canonical))
                } else {
                    listOf(MathNode.FuncHead(entry.canonical), lparenToken())
                }
                insertedNodes to Selection.collapsed(path, start + 2)
            }

            KeywordKind.SQRT -> listOf(MathNode.Root(degree = null)) to Selection.collapsed(path.child(start, 1), 0)

            KeywordKind.LIMIT -> {
                val head = MathNode.LimitHead(variable = RowNode(listOf(varToken("x"))), target = RowNode(), direction = LimitDirection.BOTH)
                listOf(head, lparenToken()) to Selection.collapsed(path.child(start, 1), 0)
            }

            KeywordKind.INTEGRAL -> listOf(MathNode.IntegralNode()) to Selection.collapsed(path.child(start, 2), 0)
            KeywordKind.CONSTANT -> listOf(constToken(entry.canonical)) to Selection.collapsed(path, start + 1)
            KeywordKind.GREEK_VAR -> listOf(varToken(entry.canonical)) to Selection.collapsed(path, start + 1)
        }
        val newRoot = TreeOps.replaceRow(workingRoot, path) { r ->
            val list = r.children.toMutableList()
            list.subList(start, end).clear()
            list.addAll(start, nodes)
            RowNode(list.toList())
        }
        val shouldSwallow = (entry.kind == KeywordKind.FUNC && !attachedExistingParen) || entry.kind == KeywordKind.SQRT
        return MathEditorEngine.mutate(
            originalState,
            newRoot,
            nextSel,
            swallowNextOpenParen = shouldSwallow,
        )
    }

    private enum class KeywordKind { FUNC, SQRT, LIMIT, INTEGRAL, CONSTANT, GREEK_VAR }
    private data class KeywordSpec(val word: String, val kind: KeywordKind, val canonical: String)

    private val HYPERBOLIC_UPGRADE = mapOf("sin" to "sinh", "cos" to "cosh", "tan" to "tanh", "cot" to "coth")

    private val ORDERED_KEYWORDS: List<KeywordSpec> = listOf(
        KeywordSpec("arcctg", KeywordKind.FUNC, "acot"),
        KeywordSpec("arccot", KeywordKind.FUNC, "acot"),
        KeywordSpec("arcsin", KeywordKind.FUNC, "asin"),
        KeywordSpec("arccos", KeywordKind.FUNC, "acos"),
        KeywordSpec("arctan", KeywordKind.FUNC, "atan"),
        KeywordSpec("arctg", KeywordKind.FUNC, "atan"),
        KeywordSpec("lambda", KeywordKind.GREEK_VAR, "λ"),
        KeywordSpec("theta", KeywordKind.GREEK_VAR, "θ"),
        KeywordSpec("alpha", KeywordKind.GREEK_VAR, "α"),
        KeywordSpec("gamma", KeywordKind.GREEK_VAR, "γ"),
        KeywordSpec("delta", KeywordKind.GREEK_VAR, "δ"),
        KeywordSpec("omega", KeywordKind.GREEK_VAR, "ω"),
        KeywordSpec("sigma", KeywordKind.GREEK_VAR, "σ"),
        KeywordSpec("sqrt", KeywordKind.SQRT, "sqrt"),
        KeywordSpec("asin", KeywordKind.FUNC, "asin"),
        KeywordSpec("acos", KeywordKind.FUNC, "acos"),
        KeywordSpec("atan", KeywordKind.FUNC, "atan"),
        KeywordSpec("acot", KeywordKind.FUNC, "acot"),
        KeywordSpec("conj", KeywordKind.FUNC, "conj"),
        KeywordSpec("beta", KeywordKind.GREEK_VAR, "β"),
        KeywordSpec("sin", KeywordKind.FUNC, "sin"),
        KeywordSpec("cos", KeywordKind.FUNC, "cos"),
        KeywordSpec("tan", KeywordKind.FUNC, "tan"),
        KeywordSpec("cot", KeywordKind.FUNC, "cot"),
        KeywordSpec("sec", KeywordKind.FUNC, "sec"),
        KeywordSpec("csc", KeywordKind.FUNC, "csc"),
        KeywordSpec("ctg", KeywordKind.FUNC, "cot"),
        KeywordSpec("log", KeywordKind.FUNC, "log10"),
        KeywordSpec("det", KeywordKind.FUNC, "det"),
        KeywordSpec("lim", KeywordKind.LIMIT, "lim"),
        KeywordSpec("int", KeywordKind.INTEGRAL, "int"),
        KeywordSpec("inf", KeywordKind.CONSTANT, "∞"),
        KeywordSpec("phi", KeywordKind.GREEK_VAR, "φ"),
        KeywordSpec("ln", KeywordKind.FUNC, "ln"),
        KeywordSpec("lg", KeywordKind.FUNC, "log10"),
        KeywordSpec("tg", KeywordKind.FUNC, "tan"),
        KeywordSpec("pi", KeywordKind.CONSTANT, "π"),
    ).sortedByDescending { it.word.length }
}
