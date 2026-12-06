package org.rustmath.editor

import org.rustmath.editor.headless.HeadlessEditorSession
import org.rustmath.editor.model.MathNode
import org.rustmath.ui.math.FormulaLayoutMetrics
import kotlin.test.Test
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class FormulaLayoutInvariantsTest {
    @Test
    fun threeStoryFractionWithCubeRootHasZeroChildOverlaps() {
        val s = HeadlessEditorSession()
        s.runScript("( a + b ) / c -> / d up expand expand cbrt")
        val rootBox = FormulaLayoutMetrics.measureRow(s.state.root)
        assertTrue(rootBox.width > 0f && rootBox.height > 0f)
        assertTrue(rootBox.axisY in 0f..rootBox.height)

        val outerFrac = s.state.root.children[0] as MathNode.Fraction
        val fracBox = FormulaLayoutMetrics.measureNode(outerFrac)
        val rects = fracBox.childRects.toMap()
        val num = rects["num"]!!
        val bar = rects["bar"]!!
        val den = rects["den"]!!
        assertFalse(num.overlaps(bar), "Numerator overlaps bar: $num vs $bar")
        assertFalse(bar.overlaps(den), "Bar overlaps denominator: $bar vs $den")
        assertFalse(num.overlaps(den), "Numerator overlaps denominator: $num vs $den")
        assertTrue(num.bottom < bar.top && bar.bottom < den.top)

        val cubeRoot = outerFrac.num.children[0] as MathNode.Root
        val rootNodeBox = FormulaLayoutMetrics.measureNode(cubeRoot)
        val rRects = rootNodeBox.childRects.toMap()
        val deg = rRects["degree"]!!
        val overbar = rRects["overbar"]!!
        val rad = rRects["radicand"]!!
        assertFalse(overbar.overlaps(rad), "Overbar overlaps radicand")
        assertFalse(deg.overlaps(rad), "Degree overlaps radicand")
        assertTrue(overbar.width >= rad.width, "Radical overbar must cover full radicand width")
    }

    @Test
    fun system3x3RowsAreVerticallyDisjoint() {
        val s = HeadlessEditorSession()
        s.runScript("x + y + z = 6 sys2 x - y = 0 add_row y - z = 0")
        val sys = s.state.root.children[0] as MathNode.SystemNode
        val box = FormulaLayoutMetrics.measureNode(sys)
        val rows = box.childRects.map { it.second }
        assertTrue(rows.size == 3)
        for (i in 0 until rows.lastIndex) {
            assertFalse(rows[i].overlaps(rows[i + 1]), "System rows $i and ${i + 1} overlap")
            assertTrue(rows[i].bottom < rows[i + 1].top)
        }
    }

    @Test
    fun nestedPowerBaseAndExponentNeverOverlap() {
        val s = HeadlessEditorSession()
        s.runScript("2 ^ 3 ^ 2")
        val box = FormulaLayoutMetrics.measureRow(s.state.root)
        val map = box.childRects.toMap()
        val baseRect = map["child_0"]!!
        val supRect = map["child_1"]!!
        assertFalse(baseRect.overlaps(supRect), "Base overlaps Sup: $baseRect vs $supRect")
        assertTrue(supRect.top < baseRect.top, "Sup should sit higher than base")
    }

    @Test
    fun matrix2x2CellsAreDisjoint() {
        val s = HeadlessEditorSession()
        s.runScript("mat 1 next 2 next 3 next 4")
        val mat = s.state.root.children[0] as MathNode.MatrixNode
        val box = FormulaLayoutMetrics.measureNode(mat)
        val rects = box.childRects.map { it.second }
        assertTrue(rects.size == 4)
        for (i in rects.indices) {
            for (j in i + 1 until rects.size) {
                assertFalse(rects[i].overlaps(rects[j]), "Matrix cells $i and $j overlap")
            }
        }
    }
}
