package org.rustmath.editor

import kotlinx.serialization.json.Json
import org.rustmath.editor.analysis.RowAnalyzer
import org.rustmath.editor.engine.EditorCommand
import org.rustmath.editor.headless.HeadlessEditorSession
import org.rustmath.editor.io.AstV1Migrator
import org.rustmath.editor.io.ProtocolSerializer
import org.rustmath.editor.io.TextToAstParser
import org.rustmath.editor.model.Cursor
import org.rustmath.editor.model.IncompleteReason
import org.rustmath.editor.model.InputValidation
import org.rustmath.editor.model.MathNode
import org.rustmath.editor.model.RowNode
import org.rustmath.editor.model.SlotPath
import org.rustmath.editor.model.digitToken
import org.rustmath.editor.model.lparenToken
import org.rustmath.editor.model.opToken
import org.rustmath.editor.model.postfixToken
import org.rustmath.editor.model.rparenToken
import org.rustmath.editor.model.varToken
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertTrue

/**
 * Comprehensive Phase 4 verification: prefix heads (`FuncHead`, `DerivHead`, `LimitHead`, `SigmaHead`),
 * zero-dead-zone caret navigation, head stripping & attachment, implicit arguments (`sin x^2`, `sin 30°`,
 * `sin x cos x`), `sin^2(x)` / `sin(x)^2` / `sin^-1(x)`, ODE/IVP serialization, scope-based `e`/`i`,
 * and schema v1/v2/v3 -> v4 migration.
 */
class Phase4PrefixHeadsAndOdeTest {
    @Test
    fun zeroCaretStopBetweenPrefixHeadAndOpenParenAndLogBase() {
        val s = HeadlessEditorSession().apply { runScript("sin x ->") }
        // Root: [FuncHead("sin"), (, x, )] — forbidden index 1 (`sin|(`) is never visited!
        val forbidden = RowAnalyzer.analyze(s.state.root).forbiddenCaretIndices
        assertEquals(setOf(1), forbidden)

        s.runScript("home")
        assertEquals(Cursor(SlotPath(), 0), s.state.cursor)
        s.runScript("->")
        assertEquals(Cursor(SlotPath(), 2), s.state.cursor, "MoveRight from |sin(x) must land inside sin(|x)")
        s.runScript("<-")
        assertEquals(Cursor(SlotPath(), 0), s.state.cursor, "MoveLeft from sin(|x) must land before |sin(x)")

        // Direct TapSlot at forbidden index 1 must snap cleanly off the dead zone.
        s.dispatch(EditorCommand.TapSlot(SlotPath(), 1))
        assertTrue(s.state.cursor.index !in forbidden)

        // `log_2(x)`: forbidden indices are 1 (before Sub) and 2 (before `(`).
        val logSession = HeadlessEditorSession().apply { runScript("log 2 -> x ->") }
        assertEquals(setOf(1, 2), RowAnalyzer.analyze(logSession.state.root).forbiddenCaretIndices)
        logSession.runScript("home ->")
        assertEquals(Cursor(SlotPath().child(1, 0), 0), logSession.state.cursor, "MoveRight enters Sub(2) cleanly")
        logSession.runScript("-> ->")
        assertEquals(Cursor(SlotPath(), 3), logSession.state.cursor, "Exiting Sub(2) skips '(' into log_2(|x)")
        logSession.runScript("<-")
        assertEquals(Cursor(SlotPath().child(1, 0), 1), logSession.state.cursor, "MoveLeft from log_2(|x) enters Sub(2|)")
    }

    @Test
    fun stripPrefixHeadPreservesParensAtomicDeleteRemovesEmptyHeadAndAttachNeverDuplicatesParen() {
        // 1. Strip head when non-empty: `sin(|x+1)` + `bs` -> `|(x+1)`
        val strip = HeadlessEditorSession().apply { runScript("sin x + 1 ->") }
        strip.dispatch(EditorCommand.TapSlot(SlotPath(), 2))
        strip.runScript("bs")
        assertEquals("{(x+1)}", strip.toProtocol())
        assertEquals(Cursor(SlotPath(), 0), strip.state.cursor)

        // 2. Attach new head before `(` without duplicating `(`: `|(x+1)` + `cos` -> `cos(|x+1)`
        strip.runScript("cos")
        assertEquals("{cos({x+1})}", strip.toProtocol())

        // 3. Atomic empty delete: `sin(|` + `bs` -> `|` (and `sin(|)` + `bs` -> `|`)
        val emptyGhost = HeadlessEditorSession().apply { runScript("sin bs") }
        assertTrue(emptyGhost.state.isEmpty)

        val emptyClosed = HeadlessEditorSession().apply { runScript("sin ) <- bs") }
        assertTrue(emptyClosed.state.isEmpty)

        // 4. Empty `log_□` base Backspace removes entire empty `log_□(` cleanly or strips `log_□` before `(x+1)`.
        val emptyLog = HeadlessEditorSession().apply { runScript("log bs") }
        assertTrue(emptyLog.state.isEmpty)

        val attachLog = HeadlessEditorSession().apply { runScript("ln x sq + 3 x + 2 -> = 1") }
        attachLog.dispatch(EditorCommand.TapSlot(SlotPath(), 2))
        attachLog.runScript("bs log 2")
        assertEquals("{log({x^2+3x+2},{2})=1}", attachLog.toProtocol())
    }

    @Test
    fun trigPowersInverseTrigAndImplicitArgumentsFollowExactSemantics() {
        // `sin(x)^2` (postfix Sup after explicit parens)
        val sinParenSq = HeadlessEditorSession().apply { runScript("sin x -> sq") }
        assertEquals("{(sin({x}))^2}", sinParenSq.toProtocol())

        // `sin^2(x)` (Sup attached directly to FuncHead before explicit parens)
        val sinSup2 = RowNode(
            listOf(
                MathNode.FuncHead("sin"),
                MathNode.Sup(RowNode(listOf(digitToken('2')))),
                lparenToken(),
                varToken("x"),
                rparenToken(),
            ),
        )
        assertEquals("{(sin({x}))^2}", ProtocolSerializer.serialize(sinSup2))

        // `sin^-1(x)` -> `asin({x})`
        val sinInv = RowNode(
            listOf(
                MathNode.FuncHead("sin"),
                MathNode.Sup(RowNode(listOf(opToken("−"), digitToken('1')))),
                lparenToken(),
                varToken("x"),
                rparenToken(),
            ),
        )
        assertEquals("{asin({x})}", ProtocolSerializer.serialize(sinInv))

        // Implicit argument: `sin x^2` -> `sin({x^2})`
        val sinImpSq = RowNode(
            listOf(MathNode.FuncHead("sin"), varToken("x"), MathNode.Sup(RowNode(listOf(digitToken('2'))))),
        )
        assertEquals("{sin({x^2})}", ProtocolSerializer.serialize(sinImpSq))

        // Implicit argument: `sin 30°` -> `sin({deg({30})})`
        val sinDeg = RowNode(
            listOf(MathNode.FuncHead("sin"), digitToken('3'), digitToken('0'), postfixToken("°")),
        )
        assertEquals("{sin({deg({30})})}", ProtocolSerializer.serialize(sinDeg))

        // Implicit argument boundary: `sin x cos x` and `sin x · cos x` stop cleanly before `cos`!
        val sinXCosX = RowNode(
            listOf(MathNode.FuncHead("sin"), varToken("x"), MathNode.FuncHead("cos"), varToken("x")),
        )
        assertEquals("{sin({x}) cos({x})}", ProtocolSerializer.serialize(sinXCosX))

        val sinDotCos = RowNode(
            listOf(MathNode.FuncHead("sin"), varToken("x"), opToken("·"), MathNode.FuncHead("cos"), varToken("x")),
        )
        assertEquals("{sin({x})*cos({x})}", ProtocolSerializer.serialize(sinDotCos))

        // Parenthesized `(-1)` in `sin^(-1)(x)` also resolves to `asin({x})`.
        val sinInvParen = RowNode(
            listOf(
                MathNode.FuncHead("sin"),
                MathNode.Sup(RowNode(listOf(lparenToken(), opToken("−"), digitToken('1'), rparenToken()))),
                lparenToken(),
                varToken("x"),
                rparenToken(),
            ),
        )
        assertEquals("{asin({x})}", ProtocolSerializer.serialize(sinInvParen))

        // Single-arg `InsertFunction("log", 1)` canonicalizes to `log10` for both display and wire.
        val logOne = HeadlessEditorSession().apply {
            dispatch(EditorCommand.InsertFunction("log", 1))
            runScript("1 0 0")
        }
        assertEquals("log10", (logOne.state.root.children[0] as MathNode.FuncHead).name)
        assertEquals("{log10({100})}", logOne.toProtocol())

        // Ghost `)` materializes on `->` when non-empty (undoable), and stays unclosed when empty.
        val ghostMat = HeadlessEditorSession().apply { runScript("sin x") }
        assertEquals(3, ghostMat.state.root.size)
        ghostMat.runScript("->")
        assertEquals(4, ghostMat.state.root.size, "MoveRight at end of non-empty ghost group materializes ')'")
        assertEquals("{sin({x})}", ghostMat.toProtocol())
        ghostMat.runScript("undo")
        assertEquals(3, ghostMat.state.root.size, "Undo restores unclosed ghost ')' cleanly")
        assertEquals("{sin({x})}", ghostMat.toProtocol())

        val emptyGhostRight = HeadlessEditorSession().apply { runScript("sin ->") }
        assertEquals(2, emptyGhostRight.state.root.size, "Empty ghost group must not materialize empty '()'")

        // Parser also handles bare implicit forms & RU aliases (`tg`, `ctg`, `lg`, `arcsin`, `sin^2(x)`).
        assertEquals("{tan({x})+cot({x})+log10({100})+asin({0})}", ProtocolSerializer.serialize(TextToAstParser.parse("tg(x)+ctg(x)+lg(100)+arcsin(0)")))
        assertEquals("{(sin({x}))^2}", ProtocolSerializer.serialize(TextToAstParser.parse("sin^2(x)")))
        assertEquals("{sin({x^2})}", ProtocolSerializer.serialize(TextToAstParser.parse("sin x^2")))
    }

    @Test
    fun funcNoArgDiagnosticAndDerivHeadBlurNormalization() {
        // Bare `sin` with no argument reports `FUNC_NO_ARG`.
        val bareSin = RowNode(listOf(MathNode.FuncHead("sin")))
        val v = assertIs<InputValidation.Incomplete>(ProtocolSerializer.validate(bareSin))
        assertEquals(IncompleteReason.FUNC_NO_ARG, v.reason)
        assertEquals(1, v.firstEmptyIndex)

        // `d^n/dx^n`: clearing order `2` and stepping out collapses `order = null` (`d/dx`) without losing body.
        val s = HeadlessEditorSession().apply { runScript("nderiv x cube") }
        assertEquals("{nderivation_diff({x},{2},{x^3})}", s.toProtocol())
        // Step back into DerivHead: `<-` x5 enters `variable` (`x`), then `up` enters `order` (`2`).
        s.runScript("home ->")
        assertEquals(Cursor(SlotPath().child(0, 0), 0), s.state.cursor)
        s.runScript("-> bs ->")
        // Leaving empty `order` slot normalizes DerivHead back to first-order `d/dx`!
        val head = assertIs<MathNode.DerivHead>(s.state.root.children[0])
        assertNull(head.order)
        assertEquals("{derivation_diff({x},{x^3})}", s.toProtocol())
    }

    @Test
    fun scopeBasedEAndIResolveToVariablesInsideBindersAndConstantsOutside() {
        // Outside binders: `e` and `i` (from `abc` OR `123`/`ƒ`) serialize as constants `\e` and `\i`.
        val complex = HeadlessEditorSession().apply { runScript("3 + 4 i + e") }
        assertEquals("{3+4\\i+\\e}", complex.toProtocol())

        // Inside `Σ_{i=1}^4 (i)`: `i` is bound by Σ so BOTH index and body serialize as variable `i`!
        val sigmaI = HeadlessEditorSession().apply {
            runScript("sigma 4")
            // Move into variable slot 0 (`k`), replace `k` with `i`, jump to body and insert `i`.
            dispatch(EditorCommand.TapSlot(SlotPath().child(0, 0), 1))
            runScript("bs i")
            dispatch(EditorCommand.TapSlot(SlotPath(), 2))
            runScript("i")
        }
        assertEquals("{sigma_def({i},{1},{4},{i})}", sigmaI.toProtocol())

        // Inside `∫ e de` (`e` in variable slot binds `e` inside body, while `+ e` outside remains `\e`!).
        val intE = HeadlessEditorSession().apply {
            runScript("int e")
            dispatch(EditorCommand.TapSlot(SlotPath().child(0, 3), 1))
            runScript("bs e -> + e")
        }
        assertEquals("{integral({e},{e})+\\e}", intE.toProtocol())
    }

    @Test
    fun virtualDerivativeCloseAndExplicitExitProduceTheSameSystemAndWireTree() {
        for (head in listOf("deriv", "nderiv")) {
            fun solveInput(exit: String): InputValidation.Ready {
                val editor = HeadlessEditorSession()
                editor.runScript("$head y $exit = y sys2 y ( 0 ) = 2")
                return assertIs<InputValidation.Ready>(editor.validation())
            }
            val explicit = solveInput("->")
            assertTrue(explicit.ast != null)
            assertEquals(explicit, solveInput(""))
        }
    }

    @Test
    fun odeIvpAndOutsideOdeImplicitMultiplicationFollowDistinctRules() {
        // Outside ODE system: `x(x-3) = 0` and standalone `y(0) = 2` are strictly multiplication.
        val alg = HeadlessEditorSession().apply { runScript("x ( x - 3 ) = 0") }
        assertEquals("{x*(x-3)=0}", alg.toProtocol())
        val standaloneY = HeadlessEditorSession().apply { runScript("y ( 0 ) = 2") }
        assertEquals("{y*(0)=2}", standaloneY.toProtocol())

        // Multi-letter primed identifier does not silently emit single-letter `eval_expr`.
        val multiCharPrime = RowNode(
            listOf(varToken("ab"), postfixToken("′"), lparenToken(), digitToken('0'), rparenToken()),
        )
        assertEquals("{derivation_prime({ab}) (0)}", ProtocolSerializer.serialize(multiCharPrime))

        // Inside ODE system where `y` is differentiated via `y′` or `d/dx(y)`:
        // `y(0)=2` -> `function({y},{0})`, `y′(0)=0` -> `eval_expr({y},{1},{0})`, while `x(x-1)` stays `x*(x-1)`!
        val ivp1 = HeadlessEditorSession().apply { runScript("deriv y -> = y sys2 y ( 0 ) = 2") }
        assertEquals(
            "{system({=({derivation_diff({x},{y})},{y})},{=({function({y},{0})},{2})})}",
            ivp1.toProtocol(),
        )

        val ivp2 = HeadlessEditorSession().apply {
            runScript("y dprime = x ( x - 1 ) sys2 y ( 0 ) = 0 add_row y prime ( 0 ) = 1")
        }
        assertEquals(
            "{system({=({derivation2_prime({y})},{x*(x-1)})},{=({function({y},{0})},{0})},{=({eval_expr({y},{1},{0})},{1})})}",
            ivp2.toProtocol(),
        )

        // Two consecutive single primes `y′′(0)` collapse into order-2 `eval_expr({y},{2},{0})`.
        val doublePrimeEval = HeadlessEditorSession().apply { runScript("y prime prime ( 0 ) = 5") }
        assertEquals("{eval_expr({y},{2},{0})=5}", doublePrimeEval.toProtocol())
    }

    @Test
    fun schemaV1V2V3LegacyFuncDerivLimitMigrateCleanlyToPhase4PrefixHeads() {
        val v3Json = """
            {
              "root": {
                "children": [
                  {
                    "type": "func",
                    "name": "sin",
                    "args": [{"children": [{"type": "token", "kind": "VARIABLE", "text": "x"}]}]
                  },
                  {"type": "token", "kind": "OPERATOR", "text": "+"},
                  {
                    "type": "deriv",
                    "variable": {"children": [{"type": "token", "kind": "VARIABLE", "text": "x"}]},
                    "body": {"children": [{"type": "token", "kind": "VARIABLE", "text": "x"}, {"type": "sup", "exp": {"children": [{"type": "token", "kind": "DIGIT", "text": "2"}]}}]}
                  },
                  {"type": "token", "kind": "OPERATOR", "text": "+"},
                  {
                    "type": "limit",
                    "variable": {"children": [{"type": "token", "kind": "VARIABLE", "text": "x"}]},
                    "target": {"children": [{"type": "token", "kind": "DIGIT", "text": "0"}]},
                    "body": {"children": [{"type": "token", "kind": "VARIABLE", "text": "x"}]},
                    "direction": "RIGHT"
                  }
                ]
              },
              "selection": {"anchor": {"path": {"steps": []}, "index": 0}, "focus": {"path": {"steps": []}, "index": 0}}
            }
        """.trimIndent()
        val snap = AstV1Migrator.migrateSnapshotJson(Json.parseToJsonElement(v3Json), schemaVersion = 3)
        assertIs<MathNode.FuncHead>(snap.root.children[0])
        assertTrue(snap.root.children.any { it is MathNode.DerivHead })
        assertTrue(snap.root.children.any { it is MathNode.LimitHead })
        assertEquals("{sin({x})+derivation_diff({x},{x^2})+lim_right({x},{0},{x})}", ProtocolSerializer.serialize(snap.root))

        // Foreign v4 snapshot with RU alias `tg` in `func_head` is canonicalized on load.
        val aliasJson = """{"root": {"children": [{"type": "func_head", "name": "tg"}, {"type": "token", "kind": "LPAREN", "text": "("}, {"type": "token", "kind": "VARIABLE", "text": "x"}, {"type": "token", "kind": "RPAREN", "text": ")"}]}}"""
        val aliasSnap = AstV1Migrator.migrateSnapshotJson(Json.parseToJsonElement(aliasJson), schemaVersion = 4)
        assertEquals("tan", (aliasSnap.root.children[0] as MathNode.FuncHead).name)
        assertEquals("{tan({x})}", ProtocolSerializer.serialize(aliasSnap.root))
    }
}
