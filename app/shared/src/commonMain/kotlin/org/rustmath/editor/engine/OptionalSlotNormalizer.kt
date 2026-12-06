package org.rustmath.editor.engine

import org.rustmath.editor.model.MathNode
import org.rustmath.editor.model.RowNode
import org.rustmath.editor.model.Selection
import org.rustmath.editor.model.SlotPath

/**
 * Normalizes empty optional slots (`Root.degree`, `DerivHead.order`, `IntegralNode.lower`/`upper` pair)
 * back to `null` once the cursor/selection leaves them, without pushing an undo history entry.
 */
internal object OptionalSlotNormalizer {
    fun normalizeOnBlur(root: RowNode, selection: Selection): RowNode =
        normalizeRow(root, SlotPath(), selection)

    private fun normalizeRow(row: RowNode, path: SlotPath, selection: Selection): RowNode {
        if (row.isEmpty) return row
        var changed = false
        val mapped = ArrayList<MathNode>(row.size)
        for ((idx, child) in row.children.withIndex()) {
            val updated = normalizeNode(child, path, idx, selection)
            if (updated !== child) changed = true
            mapped.add(updated)
        }
        return if (changed) RowNode(mapped.toList()) else row
    }

    private fun normalizeNode(
        node: MathNode,
        parentPath: SlotPath,
        nodeIdx: Int,
        selection: Selection,
    ): MathNode {
        if (node.activeSlotIndices().isEmpty()) return node
        return when (node) {
            is MathNode.Root -> {
                val degPath = parentPath.child(nodeIdx, 0)
                val radPath = parentPath.child(nodeIdx, 1)
                val newRad = normalizeRow(node.radicand, radPath, selection)
                val curDeg = node.degree
                val newDeg = if (curDeg == null) {
                    null
                } else {
                    val normDeg = normalizeRow(curDeg, degPath, selection)
                    if (normDeg.isEmpty && !selectionTouches(selection, degPath)) null else normDeg
                }
                if (newDeg === curDeg && newRad === node.radicand) node else node.copy(degree = newDeg, radicand = newRad)
            }

            is MathNode.DerivHead -> {
                val orderPath = parentPath.child(nodeIdx, 0)
                val varPath = parentPath.child(nodeIdx, 1)
                val newVar = normalizeRow(node.variable, varPath, selection)
                val curOrd = node.order
                val newOrd = if (curOrd == null) {
                    null
                } else {
                    val normOrd = normalizeRow(curOrd, orderPath, selection)
                    if (normOrd.isEmpty && !selectionTouches(selection, orderPath)) null else normOrd
                }
                if (newOrd === curOrd && newVar === node.variable) node else node.copy(order = newOrd, variable = newVar)
            }

            is MathNode.IntegralNode -> {
                val lowPath = parentPath.child(nodeIdx, 0)
                val upPath = parentPath.child(nodeIdx, 1)
                val bodyPath = parentPath.child(nodeIdx, 2)
                val varPath = parentPath.child(nodeIdx, 3)
                val newBody = normalizeRow(node.body, bodyPath, selection)
                val newVar = normalizeRow(node.variable, varPath, selection)
                val curLow = node.lower
                val curUp = node.upper
                val (newLow, newUp) = if (curLow == null || curUp == null) {
                    null to null
                } else {
                    val normLow = normalizeRow(curLow, lowPath, selection)
                    val normUp = normalizeRow(curUp, upPath, selection)
                    val boundsTouched = selectionTouches(selection, lowPath) || selectionTouches(selection, upPath)
                    // Bounds collapse only as a pair when both are empty; partial bounds stay open so typed limits are never discarded.
                    if (normLow.isEmpty && normUp.isEmpty && !boundsTouched) {
                        null to null
                    } else {
                        normLow to normUp
                    }
                }
                if (newLow === curLow && newUp === curUp && newBody === node.body && newVar === node.variable) {
                    node
                } else {
                    node.copy(lower = newLow, upper = newUp, body = newBody, variable = newVar)
                }
            }

            else -> {
                var current = node
                for (slotIdx in node.activeSlotIndices()) {
                    val oldSlot = current.slotAt(slotIdx)
                    val newSlot = normalizeRow(oldSlot, parentPath.child(nodeIdx, slotIdx), selection)
                    if (newSlot !== oldSlot) {
                        current = current.withSlot(slotIdx, newSlot)
                    }
                }
                current
            }
        }
    }

    private fun selectionTouches(selection: Selection, slotPath: SlotPath): Boolean =
        slotPath.isPrefixOf(selection.anchor.path) || slotPath.isPrefixOf(selection.focus.path)
}
