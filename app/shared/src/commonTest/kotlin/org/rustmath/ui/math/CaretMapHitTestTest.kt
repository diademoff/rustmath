package org.rustmath.ui.math

import androidx.compose.ui.geometry.Offset
import androidx.compose.ui.geometry.Rect
import org.rustmath.editor.model.Cursor
import org.rustmath.editor.model.MathNode
import org.rustmath.editor.model.RowNode
import org.rustmath.editor.model.SlotPath
import org.rustmath.editor.model.TokenKind
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNull

class CaretMapHitTestTest {
    @Test
    fun emptyMapReturnsNull() {
        val map = CaretMap()
        assertNull(map.hitTest(Offset(10f, 10f)))
    }

    @Test
    fun singleRowLeftHalfAndRightHalfVoronoiIncludingIndexZero() {
        val map = CaretMap()
        val root = SlotPath()
        map.registerSlot(SlotBounds(root, rect = Rect(0f, 0f, 120f, 40f), isEmpty = false))
        map.registerRowCarets(
            root,
            listOf(
                CaretAnchor(root, 0, x = 0f, yTop = 0f, yBottom = 40f),
                CaretAnchor(root, 1, x = 40f, yTop = 0f, yBottom = 40f),
                CaretAnchor(root, 2, x = 80f, yTop = 0f, yBottom = 40f),
                CaretAnchor(root, 3, x = 120f, yTop = 0f, yBottom = 40f),
            ),
        )

        assertEquals(Cursor(root, 0), map.hitTest(Offset(10f, 20f)))
        assertEquals(Cursor(root, 0), map.hitTest(Offset(-30f, 20f)))
        assertEquals(Cursor(root, 1), map.hitTest(Offset(25f, 20f)))
        assertEquals(Cursor(root, 1), map.hitTest(Offset(55f, 20f)))
        assertEquals(Cursor(root, 2), map.hitTest(Offset(65f, 20f)))
        assertEquals(Cursor(root, 3), map.hitTest(Offset(160f, 20f)))
    }

    @Test
    fun siblingScriptSlotNeverStealsExactHitInsideBaseSlot() {
        val map = CaretMap()
        val root = SlotPath()
        val basePath = root.child(0, 0)
        val expPath = root.child(0, 1)

        map.registerSlot(SlotBounds(root, rect = Rect(0f, 0f, 44f, 52f), isEmpty = false))
        map.registerRowCarets(
            root,
            listOf(
                CaretAnchor(root, 0, x = 0f, yTop = 12f, yBottom = 48f),
                CaretAnchor(root, 1, x = 44f, yTop = 12f, yBottom = 48f),
            ),
        )
        map.registerSlot(SlotBounds(basePath, rect = Rect(4f, 14f, 22f, 52f), isEmpty = false))
        map.registerRowCarets(
            basePath,
            listOf(
                CaretAnchor(basePath, 0, x = 4f, yTop = 14f, yBottom = 52f),
                CaretAnchor(basePath, 1, x = 22f, yTop = 14f, yBottom = 52f),
            ),
        )
        map.registerSlot(SlotBounds(expPath, rect = Rect(24f, 0f, 40f, 22f), isEmpty = false))
        map.registerRowCarets(
            expPath,
            listOf(
                CaretAnchor(expPath, 0, x = 24f, yTop = 0f, yBottom = 22f),
                CaretAnchor(expPath, 1, x = 40f, yTop = 0f, yBottom = 22f),
            ),
        )

        assertEquals(Cursor(basePath, 1), map.hitTest(Offset(22f, 32f)))
        assertEquals(Cursor(basePath, 0), map.hitTest(Offset(4f, 32f)))
        assertEquals(Cursor(expPath, 0), map.hitTest(Offset(24f, 11f)))
        assertEquals(Cursor(expPath, 1), map.hitTest(Offset(40f, 11f)))
        assertEquals(Cursor(expPath, 1), map.hitTest(Offset(46f, 6f)))
        assertEquals(Cursor(root, 0), map.hitTest(Offset(0f, 30f)))
        assertEquals(Cursor(root, 1), map.hitTest(Offset(44f, 34f)))
    }

    @Test
    fun whitespaceAboveWideDenominatorHitsNarrowNumeratorEvenWithRootRegistered() {
        val map = CaretMap()
        val root = SlotPath()
        val numPath = root.child(0, 0)
        val denPath = root.child(0, 1)

        map.registerSlot(SlotBounds(root, rect = Rect(0f, 0f, 212f, 76f), isEmpty = false))
        map.registerRowCarets(
            root,
            listOf(
                CaretAnchor(root, 0, x = 0f, yTop = 22f, yBottom = 54f),
                CaretAnchor(root, 1, x = 212f, yTop = 22f, yBottom = 54f),
            ),
        )
        map.registerSlot(SlotBounds(numPath, rect = Rect(98f, 0f, 114f, 28f), isEmpty = false))
        map.registerSlotHitArea(numPath, Rect(6f, 0f, 206f, 34f))
        map.registerRowCarets(
            numPath,
            listOf(
                CaretAnchor(numPath, 0, x = 98f, yTop = 0f, yBottom = 28f),
                CaretAnchor(numPath, 1, x = 114f, yTop = 0f, yBottom = 28f),
            ),
        )
        map.registerSlot(SlotBounds(denPath, rect = Rect(12f, 44f, 200f, 76f), isEmpty = false))
        map.registerSlotHitArea(denPath, Rect(6f, 40f, 206f, 76f))
        map.registerRowCarets(
            denPath,
            listOf(
                CaretAnchor(denPath, 0, x = 12f, yTop = 44f, yBottom = 76f),
                CaretAnchor(denPath, 1, x = 200f, yTop = 44f, yBottom = 76f),
            ),
        )

        assertEquals(Cursor(numPath, 0), map.hitTest(Offset(25f, 14f)))
        assertEquals(Cursor(numPath, 1), map.hitTest(Offset(190f, 14f)))
        assertEquals(Cursor(root, 0), map.hitTest(Offset(0f, 38f)))
    }

    @Test
    fun outerMarginTapHitsRootEdgeEvenWhenFormulaStartsWithEmptyOrScriptSlot() {
        val map = CaretMap()
        val root = SlotPath()
        val degPath = root.child(0, 0)

        map.registerSlot(SlotBounds(root, rect = Rect(0f, 0f, 90f, 52f), isEmpty = false))
        map.registerRowCarets(
            root,
            listOf(
                CaretAnchor(root, 0, x = 0f, yTop = 12f, yBottom = 44f),
                CaretAnchor(root, 1, x = 90f, yTop = 12f, yBottom = 44f),
            ),
        )
        map.registerSlot(SlotBounds(degPath, rect = Rect(4f, 0f, 22f, 20f), isEmpty = true))
        map.registerRowCarets(degPath, listOf(CaretAnchor(degPath, 0, x = 13f, yTop = 2f, yBottom = 18f)))

        assertEquals(Cursor(root, 0), map.hitTest(Offset(-6f, 28f)))
        assertEquals(Cursor(root, 0), map.hitTest(Offset(0f, 28f)))
        assertEquals(Cursor(degPath, 0), map.hitTest(Offset(13f, 10f)))
    }

    @Test
    fun pruneInvalidRemovesStaleSlotsHitAreasAndOutOfRangeAnchors() {
        val map = CaretMap()
        val root = SlotPath()
        val staleChild = root.child(0, 0)
        map.registerSlot(SlotBounds(root, Rect(0f, 0f, 100f, 40f), isEmpty = false))
        map.registerSlot(SlotBounds(staleChild, Rect(0f, 0f, 40f, 20f), isEmpty = false))
        map.registerSlotHitArea(staleChild, Rect(0f, 0f, 40f, 20f))
        map.registerRowCarets(
            root,
            listOf(
                CaretAnchor(root, 0, 0f, 0f, 40f),
                CaretAnchor(root, 1, 50f, 0f, 40f),
                CaretAnchor(root, 2, 100f, 0f, 40f),
            ),
        )
        map.registerRowCarets(staleChild, listOf(CaretAnchor(staleChild, 0, 0f, 0f, 20f)))

        val newRoot = RowNode(listOf(MathNode.Token(TokenKind.VARIABLE, "x")))
        map.pruneInvalid(newRoot)

        assertNull(map.slotBoundsFor(staleChild))
        assertNull(map.anchorFor(Cursor(staleChild, 0)))
        assertNull(map.anchorFor(Cursor(root, 2)))
    }
}
