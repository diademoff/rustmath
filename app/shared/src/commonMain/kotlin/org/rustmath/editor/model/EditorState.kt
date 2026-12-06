package org.rustmath.editor.model

import kotlinx.serialization.Serializable

enum class UndoGroupKind {
    NONE,
    DIGIT_RUN,
    LETTER_RUN,
}

@Serializable
data class EditorSnapshot(
    val root: RowNode = RowNode(),
    val selection: Selection = Selection(),
)

data class EditorState(
    val root: RowNode = RowNode(),
    val selection: Selection = Selection(),
    val undoStack: List<EditorSnapshot> = emptyList(),
    val redoStack: List<EditorSnapshot> = emptyList(),
    val clipboard: List<MathNode>? = null,
    // Ephemeral session flags (not persisted): linear-origin slots, hardware paren pairing, undo coalescing.
    val linearSlotPath: SlotPath? = null,
    val swallowNextOpenParen: Boolean = false,
    val hardwareParenExitPath: SlotPath? = null,
    val lastUndoGroup: UndoGroupKind = UndoGroupKind.NONE,
    val lastUndoPath: SlotPath? = null,
    val lastUndoIndex: Int = -1,
) {
    val cursor: Cursor get() = TreeOps.clampCursor(root, selection.focus)
    val hasSelection: Boolean get() = !TreeOps.normalizeSelection(root, selection).isEmpty
    val canUndo: Boolean get() = undoStack.isNotEmpty()
    val canRedo: Boolean get() = redoStack.isNotEmpty()
    val isEmpty: Boolean get() = root.isEmpty

    fun snapshot(): EditorSnapshot = EditorSnapshot(root = root, selection = selection)

    companion object {
        val EMPTY = EditorState()
        const val MAX_UNDO_DEPTH = 120

        fun fromSnapshot(snapshot: EditorSnapshot): EditorState {
            val clamped = Selection(
                anchor = TreeOps.clampCursor(snapshot.root, snapshot.selection.anchor),
                focus = TreeOps.clampCursor(snapshot.root, snapshot.selection.focus),
            )
            return EditorState(root = snapshot.root, selection = clamped)
        }
    }
}

enum class IncompleteReason {
    EMPTY_SLOT,
    TRAILING_OPERATOR,
    TRAILING_RELATION,
    MISSING_BASE,
    EMPTY_GROUP,
    FUNC_NO_ARG,
}

sealed interface InputValidation {
    data object Empty : InputValidation
    data class Incomplete(
        val firstEmptySlot: SlotPath? = null,
        val reason: IncompleteReason,
        val firstEmptyIndex: Int = 0,
    ) : InputValidation

    data class Ready(val protocol: String) : InputValidation
}

data class ContextCapabilities(
    val canExpandSelection: Boolean,
    val canShrinkSelection: Boolean,
    val hasSelection: Boolean,
    val canSlurpRight: Boolean,
    val canUnwrap: Boolean,
    val canConvertSqrtToNthRoot: Boolean,
    val canConvertNthRootToSqrt: Boolean,
    val canToggleIntegralBounds: Boolean = false,
    val canSwapFraction: Boolean,
    val insideSystem: Boolean,
    val canRemoveSystemRow: Boolean,
    val insideMatrix: Boolean = false,
    val canCutOrCopy: Boolean,
    val canPaste: Boolean,
    val canUndo: Boolean,
    val canRedo: Boolean,
)
