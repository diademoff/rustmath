package org.rustmath.editor

import kotlinx.serialization.json.Json
import org.rustmath.editor.analysis.RowAnalyzer
import org.rustmath.editor.engine.EditorCommand
import org.rustmath.editor.headless.HeadlessEditorSession
import org.rustmath.editor.io.AstV1Migrator
import org.rustmath.editor.io.ProtocolSerializer
import org.rustmath.editor.io.TextToAstParser
import org.rustmath.editor.model.BinomKind
import org.rustmath.editor.model.IncompleteReason
import org.rustmath.editor.model.InputValidation
import org.rustmath.editor.model.MathNode
import org.rustmath.editor.model.SlotPath
import org.rustmath.editor.model.TreeOps
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class AstV2ModelAndRowAnalyzerTest {
    @Test
    fun postfixSupAfterFractionOrRootInsertsRealEditableParens() {
        val s1 = HeadlessEditorSession()
        s1.runScript("a / b -> sq")
        assertEquals("{(frac({a},{b}))^2}", s1.toProtocol())
        assertEquals("(Frac(a, b))Sup(2)|", s1.toDebugTree())

        val s2 = HeadlessEditorSession()
        s2.runScript("sqrt x -> ^ 3")
        assertEquals("{(root2({x}))^3}", s2.toProtocol())
        assertEquals("(Sqrt(x))Sup(3|)", s2.toDebugTree())
    }

    @Test
    fun powerAfterSupEntersRightAssociativelyAndEmptyBasePlacesCursorBeforeSup() {
        val s1 = HeadlessEditorSession()
        s1.runScript("2 ^ 3 -> ^ 2")
        assertEquals("{2^(3^2)}", s1.toProtocol())

        val s2 = HeadlessEditorSession()
        s2.runScript("sq")
        assertEquals("|Sup(2)", s2.toDebugTree())
        val inc = assertIs<InputValidation.Incomplete>(s2.validation())
        assertEquals(IncompleteReason.MISSING_BASE, inc.reason)
        assertEquals(SlotPath(), inc.firstEmptySlot)
        assertEquals(0, inc.firstEmptyIndex)

        s2.runScript("x")
        assertEquals("x|Sup(2)", s2.toDebugTree())
        val ready = assertIs<InputValidation.Ready>(s2.validation())
        assertEquals("{x^2}", ready.protocol)
    }

    @Test
    fun postfixSubscriptAndModifiersBindAndSerializeCleanly() {
        val s = HeadlessEditorSession()
        s.runScript("a _ 1 -> sq + 5 ! + sin 90 deg")
        assertEquals("{a_1^2+factorial({5})+sin({deg({90})})}", s.toProtocol())

        // Subscript on empty row is a safe no-op (never produces lone `_`).
        val empty = HeadlessEditorSession()
        empty.runScript("_")
        assertTrue(empty.state.isEmpty)

        // Double prime inserts two `′` tokens so single Backspace steps `y″ -> y′`.
        val ode = HeadlessEditorSession()
        ode.runScript("y dprime")
        assertEquals("{derivation2_prime({y})}", ode.toProtocol())
        ode.runScript("bs")
        assertEquals("{derivation_prime({y})}", ode.toProtocol())
    }

    @Test
    fun optionalRootDegreeKeepsFixedRadicandSlotAndNormalizesOnBlurWithoutUndo() {
        val s = HeadlessEditorSession()
        s.runScript("nroot")
        val rootNode = assertIs<MathNode.Root>(s.state.root.children.single())
        assertNotNull(rootNode.degree)
        assertEquals(SlotPath().child(0, 0), s.state.cursor.path)
        val undoBeforeNav = s.state.undoStack.size

        // Moving into radicand (fixed slot 1) while degree is empty normalizes `degree = null` with NO undo entry!
        s.runScript("->")
        assertEquals(SlotPath().child(0, 1), s.state.cursor.path)
        assertNull((s.state.root.children.single() as MathNode.Root).degree)
        assertEquals(undoBeforeNav, s.state.undoStack.size)

        // Typing into radicand still targets slot 1; toggling degree activates slot 0 without shifting slot 1!
        s.runScript("x toggle_root")
        assertEquals(SlotPath().child(0, 0), s.state.cursor.path)
        assertNotNull((s.state.root.children.single() as MathNode.Root).degree)
        s.runScript("4")
        assertEquals("{root({4},{x})}", s.toProtocol())
    }

    @Test
    fun optionalIntegralBoundsToggleAsPairKeepFixedBodySlotAndNormalizeOnBlur() {
        val s = HeadlessEditorSession()
        s.runScript("int x sq")
        val indef = assertIs<MathNode.IntegralNode>(s.state.root.children.single())
        assertNull(indef.lower)
        assertNull(indef.upper)
        // Body is ALWAYS fixed slot 2, variable is ALWAYS fixed slot 3!
        assertEquals(SlotPath().child(0, 2), s.state.cursor.path)
        assertEquals("{integral({x^2},{x})}", s.toProtocol())

        // Toggle bounds on -> focuses slot 0 (`lower`)
        s.runScript("toggle_int")
        assertEquals(SlotPath().child(0, 0), s.state.cursor.path)
        val undoBeforeNav = s.state.undoStack.size

        // Moving from empty lower -> empty upper stays within bounds pair (must NOT collapse yet!)
        s.runScript("->")
        assertEquals(SlotPath().child(0, 1), s.state.cursor.path)
        assertTrue((s.state.root.children.single() as MathNode.IntegralNode).isDefinite)

        // Blurring out of both empty bounds into body (slot 2) collapses BOTH bounds to null without undo!
        s.runScript("->")
        assertEquals(SlotPath().child(0, 2), s.state.cursor.path)
        assertNull((s.state.root.children.single() as MathNode.IntegralNode).lower)
        assertNull((s.state.root.children.single() as MathNode.IntegralNode).upper)
        assertEquals(undoBeforeNav, s.state.undoStack.size)
    }

    @Test
    fun binomAndMatrix2dNavigationAndRowColEditingWorkCleanly() {
        val b = HeadlessEditorSession()
        b.runScript("choose 5 -> 2 -> + perm 5 -> 2")
        assertEquals("{choose({5},{2})+permutation({5},{2})}", b.toProtocol())
        assertEquals(BinomKind.CHOOSE, (b.state.root.children[0] as MathNode.Binom).kind)
        assertEquals(BinomKind.PERMUTATION, (b.state.root.children[2] as MathNode.Binom).kind)

        val m = HeadlessEditorSession()
        m.runScript("mat 1 -> 2 -> 3 -> 4")
        assertEquals("{mat({mat_row({1},{2})},{mat_row({3},{4})})}", m.toProtocol())

        // 2D up/down navigation in Matrix: from (1,1) -> up goes to (0,1)!
        m.runScript("up")
        assertEquals(SlotPath().child(0, 1), m.state.cursor.path)

        // Add row -> 3x2, then Backspace on empty row removes it back to 2x2!
        m.runScript("add_mat_row")
        assertEquals(3, (m.state.root.children.single() as MathNode.MatrixNode).rowCount)
        m.runScript("bs")
        assertEquals(2, (m.state.root.children.single() as MathNode.MatrixNode).rowCount)

        // Add col -> 2x3, then Backspace on empty col removes it back to 2x2!
        m.runScript("add_mat_col")
        assertEquals(3, (m.state.root.children.single() as MathNode.MatrixNode).colCount)
        m.runScript("bs")
        assertEquals(2, (m.state.root.children.single() as MathNode.MatrixNode).colCount)
    }

    @Test
    fun v1JsonDraftWithPowerParensSqrtNthRootAndIndefiniteIntegralMigratesCleanly() {
        val v1Json = """
            {
              "root": {
                "children": [
                  {
                    "type": "power",
                    "base": {
                      "children": [
                        {
                          "type": "parens",
                          "inner": {
                            "children": [
                              {"type": "token", "kind": "VARIABLE", "text": "x"},
                              {"type": "token", "kind": "OPERATOR", "text": "+"},
                              {"type": "token", "kind": "DIGIT", "text": "1"}
                            ]
                          }
                        }
                      ]
                    },
                    "exp": {"children": [{"type": "token", "kind": "DIGIT", "text": "2"}]}
                  },
                  {"type": "token", "kind": "OPERATOR", "text": "+"},
                  {
                    "type": "sqrt",
                    "radicand": {"children": [{"type": "token", "kind": "VARIABLE", "text": "y"}]}
                  },
                  {"type": "token", "kind": "OPERATOR", "text": "+"},
                  {
                    "type": "nth_root",
                    "degree": {"children": [{"type": "token", "kind": "DIGIT", "text": "3"}]},
                    "radicand": {"children": []}
                  },
                  {"type": "token", "kind": "OPERATOR", "text": "+"},
                  {
                    "type": "integral",
                    "body": {"children": [{"type": "token", "kind": "VARIABLE", "text": "t"}]},
                    "variable": {"children": [{"type": "token", "kind": "VARIABLE", "text": "t"}]}
                  }
                ]
              },
              "selection": {
                "anchor": {"path": {"steps": [{"nodeIndex": 2, "slotIndex": 0}]}, "index": 1},
                "focus": {"path": {"steps": [{"nodeIndex": 2, "slotIndex": 0}]}, "index": 1}
              }
            }
        """.trimIndent()

        val snap = AstV1Migrator.migrateSnapshotJson(Json.parseToJsonElement(v1Json), schemaVersion = 1)
        // Incomplete draft preserved: nth_root radicand stays empty!
        assertTrue(snap.root.containsEmptySlots())
        assertEquals("{(x+1)^2+root2({y})+root({3},{})+integral({t},{t})}", ProtocolSerializer.serialize(snap.root))
        // Cursor is valid and clamped inside migrated root.
        assertNotNull(TreeOps.rowAt(snap.root, snap.selection.focus.path))

        // History reparsing produces native prefix `FuncHead("det")` + fluid parens + MatrixNode.
        val histMat = AstV1Migrator.migrateHistoryRoot("{det({mat({mat_row({1},{2})},{mat_row({3},{4})})})}", null, 1)
        val detHead = assertIs<MathNode.FuncHead>(histMat.children[0])
        assertEquals("det", detHead.name)
        assertIs<MathNode.MatrixNode>(histMat.children[2])
    }

    @Test
    fun rowAnalyzerEmptyGroupAndRoundTripSerializeParseStayConsistent() {
        val emptyParen = HeadlessEditorSession().apply { runScript("(") }
        val v = assertIs<InputValidation.Incomplete>(emptyParen.validation())
        assertEquals(IncompleteReason.EMPTY_GROUP, v.reason)
        assertEquals(1, v.firstEmptyIndex)

        val cases = listOf(
            "{2x^3+a_1^2}",
            "{(a+b)^2}",
            "{root2({x})+root({3},{y})}",
            "{choose({5},{2})+permutation({6},{3})}",
            "{mat({mat_row({1},{2})},{mat_row({3},{4})})}",
            "{integral({x^2},{x})+integral_def({0},{1},{x},{x})}",
        )
        for (proto in cases) {
            val parsed = TextToAstParser.parse(proto)
            RowAnalyzer.analyze(parsed)
            assertEquals(proto, ProtocolSerializer.serialize(parsed), "Round-trip drift for $proto")
        }

        // Non-uniform matrix JSON and unknown legacy node types degrade safely without throwing.
        val messyJson = """
            {
              "root": {
                "children": [
                  {"type": "unknown_future_node", "foo": 1},
                  {"type": "matrix", "rows": [[{"children": [{"type": "token", "kind": "DIGIT", "text": "1"}]}], [{"children": [{"type": "token", "kind": "DIGIT", "text": "2"}]}, {"children": [{"type": "token", "kind": "DIGIT", "text": "3"}]}]]}
                ]
              }
            }
        """.trimIndent()
        val migrated = AstV1Migrator.migrateSnapshotJson(Json.parseToJsonElement(messyJson), schemaVersion = 2)
        val mat = assertIs<MathNode.MatrixNode>(migrated.root.children.single())
        assertEquals(2, mat.rowCount)
        assertEquals(2, mat.colCount)

        // Base-less Sup followed by `!` keeps unified RowAnalyzer gate (missing base, cursor before `!`).
        val noBaseChain = HeadlessEditorSession().apply { runScript("sq -> !") }
        val noBaseVal = assertIs<InputValidation.Incomplete>(noBaseChain.validation())
        assertEquals(IncompleteReason.MISSING_BASE, noBaseVal.reason)
    }
}
