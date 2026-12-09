package org.rustmath.editor

import org.rustmath.editor.engine.EditorCommand
import org.rustmath.editor.headless.HeadlessEditorSession
import org.rustmath.editor.io.ProtocolSerializer
import org.rustmath.editor.io.TextToAstParser
import org.rustmath.editor.model.Cursor
import org.rustmath.editor.model.SlotPath
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

/**
 * Comprehensive Phase 5 verification:
 * - Relation auto-exit (`1/2 = x`, `2^x = 8` with zero arrows).
 * - Linear-origin slots (`^`, `/`, `_`) vs touch boxed template slots (`□ⁿ`).
 * - Linear `)` outer-paren strip & exit (`x^(n+1)+2`, `1/(x+1)+2`).
 * - Two-sided smart operator and relation replacement preserving valid unary `−`.
 * - Full intuitive Backspace table (`x²|` -> `x³|` in 2 actions; all 5 fraction cases).
 * - Physical keyboard auto-name conversion, two-char relations (`<=`, `>=`, `!=`), `Space`, `Ctrl+A`.
 * - Plaintext hardware <-> touch protocol parity and smart paste (`²³⁻¹`, `log₂`, `x2y`, `{6/2 3}`).
 */
class Phase5SmartInputAndHardwareTest {
    @Test
    fun relationAutoExitsFromFractionPowerRootAbsUpToRootOrSystemRow() {
        // `1 / 2 = x` needs zero arrows!
        val fracEq = HeadlessEditorSession().apply { runScript("1 / 2 = x") }
        assertEquals("{frac({1},{2})=x}", fracEq.toProtocol())

        // `2 ^ x = 8` needs zero arrows!
        val powEq = HeadlessEditorSession().apply { runScript("2 ^ x = 8") }
        assertEquals("{2^x=8}", powEq.toProtocol())

        // Touch template `□ⁿ` stays boxed for `x + 1`, then exits on `=` -> `{2^(x+1)=8}` with zero arrows!
        val touchExp = HeadlessEditorSession().apply { runScript("2 ^ x + 1 = 8") }
        assertEquals("{2^(x+1)=8}", touchExp.toProtocol())

        // `sqrt(x + 1) = 3` and `|2x - 1| <= 5` exit cleanly on relation with zero arrows.
        val rootEq = HeadlessEditorSession().apply { runScript("sqrt x + 1 = 3") }
        assertEquals("{root2({x+1})=3}", rootEq.toProtocol())

        val absIneq = HeadlessEditorSession().apply { runScript("abs 2 x - 1 <= 5") }
        assertEquals("{abs({2x-1})<=5}", absIneq.toProtocol())

        // Inside SystemNode row 0: `1 / 2 = y` exits Fraction ONLY to SystemNode row 0 (not out of SystemNode!).
        val sysFrac = HeadlessEditorSession().apply { runScript("sys2 1 / 2 = y down x = 3") }
        assertEquals("{system({=({frac({1},{2})},{y})},{=({x},{3})})}", sysFrac.toProtocol())

        // Inside Integral body and Matrix cell: relation exits up to root.
        val intEq = HeadlessEditorSession().apply { runScript("int x = 1") }
        assertEquals("{integral({x},{x})=1}", intEq.toProtocol())
        val matEq = HeadlessEditorSession().apply { runScript("mat 1 -> 2 -> 3 -> 4 = 0") }
        assertEquals("{mat({mat_row({1},{2})},{mat_row({3},{4})})=0}", matEq.toProtocol())
    }

    @Test
    fun linearSlotsAutoExitOnDelimitersSpaceAndStripRedundantOuterParensOnClose() {
        // Linear `^`: `e^-x+1` keeps unary `-` inside empty Sup, then `+` auto-exits Sup!
        val expNeg = HeadlessEditorSession().apply { runScript("hw:e^-x+1") }
        assertEquals("{\\e^(-x)+1}", expNeg.toProtocol())

        // Linear `^` with grouped exponent: `x^(n+1)+2` strips redundant outer parens inside Sup and exits!
        val expGrouped = HeadlessEditorSession().apply { runScript("hw:x^(n+1)+2") }
        assertEquals("{x^(n+1)+2}", expGrouped.toProtocol())
        assertEquals("xSup(n+1)+2|", expGrouped.toDebugTree())

        // Linear `/`: `1/2+3` exits denominator on `+`; `1/(x+1)+2` strips outer parens and exits!
        val linFrac = HeadlessEditorSession().apply { runScript("hw:1/2+3") }
        assertEquals("{frac({1},{2})+3}", linFrac.toProtocol())

        val linFracGrouped = HeadlessEditorSession().apply { runScript("hw:1/(x+1)+2") }
        assertEquals("{frac({1},{x+1})+2}", linFracGrouped.toProtocol())
        assertEquals("Frac(1, x+1)+2|", linFracGrouped.toDebugTree())

        // Linear `/`: `1/2/3` is left-associative `(1/2)/3`.
        val leftAssocDiv = HeadlessEditorSession().apply { runScript("hw:1/2/3") }
        assertEquals("{frac({frac({1},{2})},{3})}", leftAssocDiv.toProtocol())

        // Linear `_` + Space exit: `a_1 x` exits subscript on Space!
        val linSub = HeadlessEditorSession().apply { runScript("hw:a_1 space hw:x") }
        assertEquals("{a_1 x}", linSub.toProtocol())
    }

    @Test
    fun twoSidedSmartOperatorAndRelationReplacementPreservesValidUnaryMinus() {
        // `2x+3=7` -> `2x−3≤7` in 4 actions (no Backspace needed: tap before `+`, `-`, tap before `=`, `<=`).
        val s = HeadlessEditorSession().apply { runScript("2 x + 3 = 7") }
        s.dispatch(EditorCommand.TapSlot(SlotPath(), 2)) // `2x|+3=7`
        s.runScript("-")
        assertEquals("{2x-3=7}", s.toProtocol())
        s.dispatch(EditorCommand.TapSlot(SlotPath(), 4)) // `2x-3|=7`
        s.runScript("<=")
        assertEquals("{2x-3<=7}", s.toProtocol())

        // Left-side operator replacement (`2x+|3` + `-` -> `2x−|3`).
        val leftRep = HeadlessEditorSession().apply { runScript("2 x + - 3") }
        assertEquals("{2x-3}", leftRep.toProtocol())

        // Unary minus after `×`, `÷`, `(`, `=`, slot start, and empty `Sup` is strictly preserved!
        val mulNeg = HeadlessEditorSession().apply { runScript("2 * - 3") }
        assertEquals("{2*-3}", mulNeg.toProtocol())

        val eqNeg = HeadlessEditorSession().apply { runScript("x = - 5") }
        assertEquals("{x=-5}", eqNeg.toProtocol())

        val parenNeg = HeadlessEditorSession().apply { runScript("( - x )") }
        assertEquals("{(-x)}", parenNeg.toProtocol())

        val powNeg = HeadlessEditorSession().apply { runScript("2 ^ - 1") }
        assertEquals("{2^(-1)}", powNeg.toProtocol())

        // Double unary minus at slot start is prevented (`- - x` -> `-x`).
        val dblNeg = HeadlessEditorSession().apply { runScript("- - x") }
        assertEquals("{-x}", dblNeg.toProtocol())
    }

    @Test
    fun fullIntuitiveBackspaceTableMatchesSpec() {
        // 1. `x²|` -> `x³|` in strictly 2 actions (`bs 3`)!
        val supFix = HeadlessEditorSession().apply { runScript("x sq") }
        assertEquals("xSup(2)|", supFix.toDebugTree())
        supFix.runScript("bs")
        assertEquals("xSup(|)", supFix.toDebugTree())
        supFix.runScript("3")
        assertEquals("{x^3}", supFix.toProtocol())

        // 2nd `bs` on empty `x^□|` removes `Sup` cleanly -> `x|`.
        val supDel = HeadlessEditorSession().apply { runScript("x sq bs bs") }
        assertEquals("x|", supDel.toDebugTree())
        assertEquals("{x}", supDel.toProtocol())

        // 2. Fraction table (all 5 cases):
        // Case A: `Frac(a, |b)` -> `Frac(a|, b)`
        val fA = HeadlessEditorSession().apply { runScript("a / b <- bs") }
        assertEquals("Frac(a|, b)", fA.toDebugTree())
        // Case B: `Frac(a, |□)` -> `a|`
        val fB = HeadlessEditorSession().apply { runScript("a / bs") }
        assertEquals("a|", fB.toDebugTree())
        // Case C: `Frac(|a, b)` -> `|Frac(a, b)`
        val fC = HeadlessEditorSession().apply { runScript("a / b <- <- <- bs") }
        assertEquals("|Frac(a, b)", fC.toDebugTree())
        // Case D: `Frac(|□, b)` -> `|b`
        val fD = HeadlessEditorSession().apply { runScript("/ down b up bs") }
        assertEquals("|b", fD.toDebugTree())
        // Case E: `Frac(|□, □)` -> `|`
        val fE = HeadlessEditorSession().apply { runScript("/ bs") }
        assertTrue(fE.state.isEmpty)

        // 3. Nested rightmost leaf delete (`sqrt(1 + 2/3)|` + `bs` deletes ONLY `3`!).
        val nested = HeadlessEditorSession().apply { runScript("sqrt 1 + 2 / 3 -> -> bs") }
        assertEquals("Sqrt(1+Frac(2, |))", nested.toDebugTree())

        // 4. Two-token unary-minus exponent (`e^-x` + `bs y` replaces `x` -> `e^-y` in 2 actions!).
        val negExpFix = HeadlessEditorSession().apply { runScript("hw:e^-x -> bs y") }
        assertEquals("{\\e^(-y)}", negExpFix.toProtocol())
    }

    @Test
    fun hardwareKeyboardAutoNamesTwoCharRelationsShortcutsAndTouchParity() {
        // Plaintext hardware typing (with natural `sin(x)` and `sqrt(...)` parens!) produces identical protocol to touch!
        val pairs = listOf(
            "hw:sin(x)^2+cos(x)^2=1" to "sin x -> sq + cos x -> sq = 1",
            "hw:sqrt(x^2+1)=5" to "sqrt x sq + 1 = 5",
            "hw:sqrt(x+1)+2" to "sqrt x + 1 -> + 2",
            "hw:2x+3<=7" to "2 x + 3 <= 7",
            "hw:x!=0" to "x != 0",
            "hw:x>=pi" to "x >= pi",
            "hw:tg(x)+ctg(x)" to "tan x ) + cot x )",
            "hw:arcsin(0)+lg(100)" to "asin 0 ) + log10 1 0 0 )",
            "hw:sinh(x)" to "sinh x )",
            "hw:theta+alpha" to "θ + α",
            "hw:2e+3i" to "2 e + 3 i",
            "hw:1/2 space hw:!=3" to "1 / 2 != 3",
            "hw:sqrt(x^2)+1" to "sqrt x sq -> + 1",
        )
        for ((hwScript, touchScript) in pairs) {
            val hw = HeadlessEditorSession().apply { runScript(hwScript) }
            val touch = HeadlessEditorSession().apply { runScript(touchScript) }
            assertEquals(touch.toProtocol(), hw.toProtocol(), "Hardware vs touch parity failed for '$hwScript'")
        }

        // `->` exits a linear-origin exponent cleanly (`e^-x -> + 1` -> `\e^(-x)+1`).
        val arrowExit = HeadlessEditorSession().apply { runScript("hw:e^-x -> + 1") }
        assertEquals("{\\e^(-x)+1}", arrowExit.toProtocol())

        // Hardware auto-name conversion is a single atomic undo step.
        val undoWord = HeadlessEditorSession().apply { runScript("hw:sin") }
        assertEquals("sin(|", undoWord.toDebugTree())
        undoWord.runScript("undo")
        assertEquals("si|", undoWord.toDebugTree())

        // `lim` and `int` auto-convert cleanly on physical keyboard.
        val hwLim = HeadlessEditorSession().apply { runScript("hw:lim0 -> hw:sinx)/x") }
        assertEquals("{lim({x},{0},{frac({sin({x})},{x})})}", hwLim.toProtocol())

        val hwInt = HeadlessEditorSession().apply { runScript("hw:intx^2") }
        assertEquals("{integral({x^2},{x})}", hwInt.toProtocol())

        // `Ctrl+A` selects entire root and `Esc` clears selection.
        val selAll = HeadlessEditorSession().apply { runScript("2 x + 3 = 7 select_all") }
        assertEquals("[2x+3=7]", selAll.toDebugTree())
        selAll.runScript("clear_sel")
        assertEquals(Cursor(SlotPath(), selAll.state.root.size), selAll.state.cursor)
    }

    @Test
    fun smartPasteHandlesUnicodeSuperscriptsSubscriptsBareLogAndMixedIdentifiers() {
        val supPaste = HeadlessEditorSession().apply {
            dispatch(EditorCommand.PasteText("x² + 2x⁻¹ - x³"))
        }
        assertEquals("{x^2+2x^(-1)-x^3}", supPaste.toProtocol())

        val logPaste = HeadlessEditorSession().apply {
            dispatch(EditorCommand.PasteText("log(100) + log₂(8) + log_2(16) + log₁₀(10) + sin⁻¹(0)"))
        }
        assertEquals("{log10({100})+log({8},{2})+log({16},{2})+log10({10})+asin({0})}", logPaste.toProtocol())

        // Mixed alphanumeric `x2y` splits completely into `x`, `2`, `y`.
        val splitPaste = HeadlessEditorSession().apply {
            dispatch(EditorCommand.PasteText("x2y"))
        }
        assertEquals("{x 2y}", splitPaste.toProtocol())

        // Protocol whitespace boundary `{6/2 3}` never collapses `2 3` into `23`.
        val protoSpace = TextToAstParser.parse("{6/2 3}")
        assertEquals("{6/2*3}", ProtocolSerializer.serialize(protoSpace))

        // LaTeX and Unicode indefinite integral ODEs normalize into structured IntegralNodes.
        val latexOde = TextToAstParser.parse("""\int dy/y = \int (x^2+e^x) dx""")
        assertEquals("{integral({frac({1},{y})},{y})=integral({x^2+\\e^x},{x})}", ProtocolSerializer.serialize(latexOde))

        val unicodeOde = TextToAstParser.parse("""∫ \frac{dy}{y} = ∫ (x² + eˣ)\,dx""")
        assertEquals("{integral({frac({1},{y})},{y})=integral({x^2+\\e^x},{x})}", ProtocolSerializer.serialize(unicodeOde))

        val subtractedOde = TextToAstParser.parse("""\int dy/y - \int (x^2+e^x) dx = 0""")
        assertEquals("{integral({frac({1},{y})},{y})-integral({x^2+\\e^x},{x})=0}", ProtocolSerializer.serialize(subtractedOde))
    }
}
