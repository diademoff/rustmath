package org.rustmath.editor.io

import org.rustmath.editor.model.InputValidation
import org.rustmath.editor.model.MathNode
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class LatexPastePreprocessorTest {
    @Test
    fun largeRepeatingDecimalsRetainAllDigits() {
        assertPaste("{frac({10000000123446789012},{999999999999})}", "10000000.(123456789012)")
    }

    @Test
    fun infixModKeepsRegionalDivisionAndDecimalOperands() {
        assertPaste(toProto("mod(6 ÷ 3, 2)"), "6 : 3 mod 2")
        assertPaste(toProto("mod(2.5, 2)"), "2,5 mod 2")
    }

    @Test
    fun infixModKeepsUnarySignsAfterRelations() {
        for (relation in listOf("<", ">", "≤", "≥", "=")) {
            assertPaste(toProto("x $relation mod(-7, 3)"), "x $relation -7 mod 3")
        }
    }

    @Test
    fun infixModPreservesOperandsAndAssociativity() {
        for ((infix, explicit) in listOf(
            "14 mod 2^3" to "mod(14, 2^3)",
            "2^3 mod 5" to "mod(2^3, 5)",
            "(12+2) mod (1+3)" to "mod((12+2), (1+3))",
            """2 + 17 \bmod 5 mod 2""" to "2 + mod(mod(17, 5), 2)",
            "2*7 mod 5" to "mod(2*7, 5)",
            "17 mod 5 * 2" to "mod(17, 5) * 2",
        )) assertPaste(toProto(explicit), infix)
    }

    @Test
    fun postfixChainsCannotBypassTheTreeDepthLimit() {
        assertTrue(TextToAstParser.parse("x" + "!".repeat(200)).isEmpty)
    }

    @Test
    fun pointDerivativesAndDelimiters() {
        for (text in listOf(
            """\left.\frac{d}{dx}(\sqrt{x^2+3}+\frac{2x}{x+1})\right|_{x=1}""",
            """\frac{d}{dx}(\frac{x^2-2}{x^2+2})\Big|_{x=2}""",
        )) {
            val row = TextToAstParser.parse(text)
            assertTrue(row.children.any { it is MathNode.DerivHead }, row.toString())
            val wire = ProtocolSerializer.serialize(row)
            assertTrue(wire.startsWith("{function({eval_at},{derivation_diff({x},"), wire)
            assertEquals(wire, toProto(wire))
        }
        for (bad in listOf(
            """\frac{d}{dx}(x^2)\Big|_{t=1}""", """\frac{d}{dx}(f(x))\Big|_{x=1}""",
            """\lvert x""", """\left.\frac{d}{dx}(x^2)""", "|x+1",
        )) assertTrue(TextToAstParser.parse(bad).isEmpty, bad)
        assertEquals("{abs({x-1})}", toProto("""\left\lvert x-1\right\rvert"""))
        val abs = toProto("""\int_{-1}^{2} \lvert x - 1 \rvert \, dx""")
        assertTrue(abs.contains("abs({x-1})"), abs)
    }

    @Test
    fun explicitImaginaryAndSeparatePrime() {
        val trig = toProto("""\sec^2 y \, y'""")
        assertTrue(trig.contains("sec({y})") && trig.contains("derivation_prime({y})"), trig)
        val spaced = toProto("""\begin{cases} \i z_1+z_2=\i \\ z_1-z_2=1 \end{cases}""")
        assertTrue(spaced.contains("""\i*z_1"""), spaced)
        assertEquals(spaced, toProto("""\begin{cases} iz_1+z_2=\i \\ z_1-z_2=1 \end{cases}"""))
        assertFalse(toProto("iz_1").contains("""\i*"""))
        assertEquals("""{\i*z_1}""", toProto("""\i z_1"""))
        assertTrue(LatexBoundaries.ambiguous("""\begin{cases} iz_1+z_2=i \\ z_1-z_2=1 \end{cases}"""))
    }

    private fun toProto(latex: String): String = ProtocolSerializer.serialize(TextToAstParser.parse(latex))

    @Test
    fun keepsFunctionNamesSeparatedFromGreekArguments() {
        val proto = toProto(
            """\begin{vmatrix} \cos\alpha & -\sin\alpha \\ \sin\alpha & \cos\alpha \end{vmatrix}""",
        )
        assertEquals(
            "{det({mat({mat_row({cos({α})},{-sin({α})})},{mat_row({sin({α})},{cos({α})})})})}",
            proto,
        )
    }

    @Test
    fun expandsGreekLettersAndPreservesSubscriptBoundaries() {
        val detProto = toProto(
            """\begin{vmatrix} 1 & 1 & \varepsilon \\ 1 & 1 & \varepsilon^2 \\ \varepsilon^2 & \varepsilon & 1 \end{vmatrix}""",
        )
        assertTrue(detProto.contains("ε"), detProto)
        assertFalse(detProto.contains("varepsilon"), detProto)

        val derivProto = toProto("""\frac{d}{dx}\left(\sqrt{\varphi^2(x) + \psi^2(x)}\right)""")
        assertTrue(derivProto.contains("φ"), derivProto)
        assertTrue(derivProto.contains("ψ"), derivProto)
        assertFalse(derivProto.contains("psi"), derivProto)

        val subProto = toProto("""x_1\alpha + a_2\beta""")
        assertFalse(subProto.contains("x_1α"), subProto)
        assertFalse(subProto.contains("a_2β"), subProto)
        assertTrue(subProto.contains("x_1") && subProto.contains("α"), subProto)
    }

    @Test
    fun parsesDefiniteAndIndefiniteIntegralsWithGreekVariables() {
        assertEquals(
            "{integral_def({0},{frac({\\pi},{4})},{(sin({φ}))^2},{φ})}",
            toProto("""\int_{0}^{\pi/4} \sin^{2}\varphi \, d\varphi"""),
        )
        assertEquals(
            "{integral_def({0},{frac({\\pi},{2})},{(cos({α}))^3},{α})}",
            toProto("""\int_{0}^{\pi/2} \cos^{3}\alpha \, d\alpha"""),
        )
        assertEquals(
            "{integral({sin({θ})},{θ})}",
            toProto("""\int \sin\theta \, d\theta"""),
        )
        assertEquals(
            "{integral({frac({1},{φ})},{φ})}",
            toProto("""\int \frac{d\varphi}{\varphi}"""),
        )
        assertEquals(
            "{integral_def({1},{2},{frac({1},{φ})},{φ})}",
            toProto("""\int_{1}^{2} \frac{d\varphi}{\varphi}"""),
        )
        val leading = toProto("""\int d\varphi/\varphi""")
        assertTrue(leading.startsWith("{integral(") && leading.endsWith(",{φ})}"), leading)

        val pref = toProto("""x\int x dx""")
        assertFalse(pref.contains("xintegral"), pref)
        assertTrue(pref.contains("integral({x},{x})"), pref)
    }

    @Test
    fun separatesProductsFromMatrixEnvironmentsAndAbsBars() {
        val dot = toProto("""\begin{pmatrix}4\\-2\\-4\end{pmatrix}\cdot\begin{pmatrix}6\\-3\\2\end{pmatrix}""")
        val cross = toProto("""\begin{pmatrix}3\\-1\\2\end{pmatrix}\times\begin{pmatrix}1\\2\\-1\end{pmatrix}""")
        assertEquals(2, MAT_CALL.findAll(dot).count(), dot)
        assertEquals(2, MAT_CALL.findAll(cross).count(), cross)
        assertFalse(dot.contains("cdot"), dot)
        assertFalse(cross.contains("times"), cross)

        val lnAbs = toProto("""x\ln|x|""")
        assertFalse(lnAbs.contains("lnabs"), lnAbs)
        assertTrue(lnAbs.contains("ln({abs({x})})"), lnAbs)

        val cdotAbs = toProto("""2\cdot\left|x-1\right|""")
        assertFalse(cdotAbs.contains("cdotabs"), cdotAbs)
        assertTrue(cdotAbs.contains("abs({x-1})"), cdotAbs)
    }

    @Test
    fun handlesRichLogarithmArgumentsWithoutGluingOrCorruption() {
        val prod = toProto("""\ln x\cdot\log_{10}x-\ln a\cdot\log_a x""")
        assertFalse(prod.contains("cdot"), prod)
        assertTrue(prod.contains("log({x},{10})"), prod)
        assertTrue(prod.contains("log({x},{a})"), prod)

        val absArg = toProto("""\log_2 |x-1|""")
        assertTrue(absArg.contains("log({abs({x-1})},{2})"), absArg)

        val sinArg = toProto("""\log_2 \sin(x)""")
        assertTrue(sinArg.contains("log({sin({x})},{2})"), sinArg)

        val rootArg = toProto("""\log_2 \sqrt[3]{x}""")
        assertTrue(rootArg.contains("log({root({3},{x})},{2})"), rootArg)

        val piSq = toProto("""\log_2 \pi^2""")
        assertTrue(piSq.contains("log({\\pi^2},{2})"), piSq)

        val greekExp = toProto("""\log_2 x^\alpha""")
        assertTrue(greekExp.contains("log({x^α},{2})"), greekExp)

        val dec = toProto("""\log_{10} 2.5""")
        assertTrue(dec.contains("log({2.5},{10})"), dec)

        val subPlain = toProto("""\log_2 x_1""")
        assertTrue(subPlain.contains("log({x_1},{2})"), subPlain)

        val subBraced = toProto("""\log_2 x_{1}""")
        assertTrue(subBraced.startsWith("{log({") && subBraced.endsWith("},{2})}"), subBraced)
        assertFalse(subBraced.contains("){1}"), subBraced)

        val logPow = toProto("""\log_2^2 x""")
        assertFalse(logPow.contains("log({^"), logPow)
        assertEquals("{(log({x},{2}))^2}", logPow)

        val logBracedPow = toProto("""\log_{10}^{2}(x^2)""")
        assertEquals("{(log({x^2},{10}))^2}", logBracedPow)

        val logSupSub = toProto("""\log^{2}_{3} x""")
        assertEquals("{(log({x},{3}))^2}", logSupSub)

        val unparenSin = toProto("""\log_2 \sin x""")
        assertEquals("{log({sin({x})},{2})}", unparenSin)

        val nestedLogs = toProto("""\log_2(\log_{10} x)""")
        assertEquals("{log({log({x},{10})},{2})}", nestedLogs)

        val unparenNested = toProto("""\log_2 \log_3 x""")
        assertEquals("{log({log({x},{3})},{2})}", unparenNested)

        val greekSub = toProto("""\log_2 \alpha_1""")
        assertEquals("{log({α_1},{2})}", greekSub)

        val spacedPow = toProto("""\log_2 x ^ 2""")
        assertEquals("{log({x^2},{2})}", spacedPow)
    }

    @Test
    fun doesNotCorruptUnknownTrailingMacroInIntegral() {
        val proto = toProto("""\int x \dx""")
        assertFalse(proto.contains("integral({x \\"), proto)
    }

    @Test
    fun splitsTrailingDifferentialFractionsInIndefiniteAndDefiniteIntegrals() {
        val indef = toProto("""\int \sqrt[3]{\frac{x+1}{x-1}} \frac{dx}{(x-1)^3}""")
        assertEquals(
            "{integral({root({3},{frac({x+1},{x-1})})*frac({1},{(x-1)^3})},{x})}",
            indef,
        )

        val def = toProto("""\int_{0}^{\sqrt{2\pi}} \cos\frac{1}{x^{2}}\cdot\frac{dx}{x^{3}}""")
        assertEquals(
            "{integral_def({0},{root2({2\\pi})},{cos({frac({1},{x^2})})*frac({1},{x^3})},{x})}",
            def,
        )

        val trigFactor = toProto("""\int \sin x \frac{dx}{x}""")
        assertEquals(
            "{integral({sin({x})*frac({1},{x})},{x})}",
            trigFactor,
        )

        val logFactor = toProto("""\int \ln x \cdot \frac{dx}{x}""")
        assertEquals(
            "{integral({ln({x})*frac({1},{x})},{x})}",
            logFactor,
        )

        val sumOfDefs = toProto("""\int_{0}^{1} \frac{1}{x} dx + \int_{1}^{2} \frac{dx}{x}""")
        assertEquals(
            "{integral_def({0},{1},{frac({1},{x})},{x})+integral_def({1},{2},{frac({1},{x})},{x})}",
            sumOfDefs,
        )
    }

    @Test
    fun normalizesImplicitDerivativePasteWithoutBreakingOdeDerivative() {
        val implicit = toProto("""\frac{dy}{dx},\ x^4+y^4=x^2y^2""")
        assertEquals("{derivation_diff({x},{x^4+y^4=x^2 y^2})}", implicit)

        val ode = toProto("""\frac{dy}{dx} + y = x""")
        assertTrue(ode.contains("derivation_prime"), "Expected ODE prime derivative, got $ode")
    }

    @Test
    fun disambiguatesVectorDotAndCrossProductsWhilePreservingScalarOps() {
        val dotProto = toProto(
            """(2\begin{pmatrix}4 & -2 & -4\end{pmatrix} - 3\begin{pmatrix}6 & -3 & 2\end{pmatrix}) \cdot (\begin{pmatrix}4 & -2 & -4\end{pmatrix} + 2\begin{pmatrix}6 & -3 & 2\end{pmatrix})""",
        )
        assertTrue(dotProto.startsWith("{dot("), "Expected dot(...) call, got $dotProto")

        val crossProto = toProto(
            """(2\begin{pmatrix}3 & -1 & 2\end{pmatrix} + \begin{pmatrix}1 & 2 & -1\end{pmatrix}) \times \begin{pmatrix}1 & 2 & -1\end{pmatrix}""",
        )
        assertTrue(crossProto.startsWith("{cross("), "Expected cross(...) call, got $crossProto")

        val scalarMul = toProto("""2 \cdot 3 + 4 \times 5""")
        assertFalse(scalarMul.contains("dot("), scalarMul)
        assertFalse(scalarMul.contains("cross("), scalarMul)

        val scalarVec = toProto("""2 \cdot \begin{pmatrix}1 & 2 & 3\end{pmatrix}""")
        assertFalse(scalarVec.contains("dot("), scalarVec)

        val scalarTimesVec = toProto("""2 \times \begin{pmatrix}1 & 2 & 3\end{pmatrix}""")
        assertFalse(scalarTimesVec.contains("cross("), scalarTimesVec)

        val detProd = toProto("""\begin{vmatrix}1 & 2 \\ 3 & 4\end{vmatrix} \cdot \begin{vmatrix}5 & 6 \\ 7 & 8\end{vmatrix}""")
        assertFalse(detProd.contains("dot("), detProd)

        val matProd = toProto("""\begin{pmatrix}1 & 2 \\ 3 & 4\end{pmatrix} \cdot \begin{pmatrix}5 & 6 \\ 7 & 8\end{pmatrix}""")
        assertFalse(matProd.contains("dot("), matProd)

        val outerProd = toProto("""\begin{pmatrix}1 \\ 2\end{pmatrix} \cdot \begin{pmatrix}3 & 4\end{pmatrix}""")
        assertFalse(outerProd.contains("dot("), outerProd)

        val ivp = toProto("""\frac{dy}{dx}, y(0) = 1""")
        assertFalse(ivp.contains("derivation_diff"), ivp)
    }

    private fun assertPaste(expected: String, latex: String) {
        val parsed = TextToAstParser.parse(latex)
        assertEquals(expected, (ProtocolSerializer.validate(parsed) as InputValidation.Ready).protocol, latex)
        assertEquals(expected, toProto(expected), "Protocol round trip for $latex")
    }

    @Test
    fun splitsDoubleInequalitiesWithoutLosingTheirSharedOperandOrDirection() {
        assertPaste(
            "{system({<=({6},{x^2+5x+6})},{<=({x^2+5x+6},{12})})}",
            """6 \le x^2 + 5x + 6 \le 12""",
        )
        assertPaste(
            "{system({<({0},{abs({3x+1})})},{<({abs({3x+1})},{frac({1},{3})})})}",
            """0 < |3x + 1| < \frac{1}{3}""",
        )
        assertPaste(
            "{system({<({a},{function({f},{x})})},{<({function({f},{x})},{b})})}",
            "a < f(x) < b",
        )
        assertPaste("{system({>=({5},{(x+2)^2})},{>({(x+2)^2},{1})})}", "5 >= (x+2)² > 1")
        assertPaste("{system({<({0},{sin({x})})},{<=({sin({x})},{1})})}", """0<\sin(x)\leqslant 1""")
    }

    @Test
    fun leavesIncompleteOrNestedRelationsAndExistingProtocolsAlone() {
        for (text in listOf("0<x", "0<x<", "0<<1", "0<x=1", "0<x<1<2", "0<(x<2)", "x<y,z<2", "{0<x<2}")) {
            assertFalse(TextToAstParser.parse(text).children.any { it is MathNode.SystemNode }, text)
        }
        assertPaste("{system({<({0},{x})},{<=({y},{2})})}", """\begin{cases}0<x\\y\le 2\end{cases}""")
    }

    @Test
    fun preservesMatrixUnknownOnEitherSideAndInsideAlignedEquations() {
        val a = """\begin{pmatrix}1&2\\3&4\end{pmatrix}"""
        val b = """\begin{bmatrix}3&5\\5&9\end{bmatrix}"""
        val ma = "mat({mat_row({1},{2})},{mat_row({3},{4})})"
        val mb = "mat({mat_row({3},{5})},{mat_row({5},{9})})"
        assertPaste("{$ma X=$mb}", "$a X=$b")
        assertPaste("{X $ma=$mb}", "X$a=$b")
        assertPaste("{$ma X $mb=$ma}", """\begin{aligned}$a X$b &= $a\end{aligned}""")
        assertPaste(
            "{system({=({$ma X},{$mb})},{=({X $mb},{$ma})})}",
            """\begin{cases}$a X = $b \\ X $b = $a\end{cases}""",
        )
    }

    @Test
    fun preservesIndependentVariablesAndScopesInitialConditionsToTheOdeSystem() {
        assertPaste(
            "{system({=({derivation_diff({t},{x})},{y-x})},{=({derivation_diff({t},{y})},{y-2x})}," +
                "{=({function({x},{0})},{1})},{=({function({y},{0})},{1})})}",
            """\begin{cases}
                \frac{dx}{dt} &= y-x \\
                \dfrac {\mathrm{d} y} {d t} &= y-2x \\
                x(0) &= 1 \\ y(0) &= 1
            \end{cases}""",
        )
        assertPaste(
            "{system({=({derivation_diff({t},{x})},{x})},{=({z*(0)},{1})})}",
            """\begin{cases}\frac{dx}{dt}=x\\z(0)=1\end{cases}""",
        )
    }

    @Test
    fun distinguishesMixedNumberDivisionFromOrdinaryProducts() {
        val mixed = "mfrac({11},{1},{9})"
        assertPaste("{$mixed/2}", """11\frac{1}{9}\div 2""")
        assertPaste("{2/$mixed}", """2\div11\tfrac {1} {9}""")
        assertPaste(
            "{system({<({0},{x/$mixed})},{<=({x/$mixed},{1})})}",
            """0 < x \div 11\,\frac{1}{9} \le 1""",
        )
        assertPaste("{x^2 frac({1},{3})}", """x^2\frac{1}{3}""")
        assertPaste("{x^2 frac({1},{3})}", """x^ 2\frac{1}{3}""")
        assertPaste("{x^(-2) frac({1},{3})}", """x^-2\frac{1}{3}""")
        assertPaste("{x^(-2) frac({1},{3})}", """x^ − 2\frac{1}{3}""")
        assertPaste("{1.2 frac({1},{3})}", """1.2\frac{1}{3}""")
        assertPaste("{1.2 frac({1},{3})}", """1,2\frac{1}{3}""")
    }

    @Test
    fun distinguishesLimitSidesFromSignsOfFiniteAndInfiniteTargets() {
        for (target in listOf("2^+", "2 ^ { + }", "{2 ^ +}", "2⁺", "2 + 0")) {
            assertPaste("{lim_right({x},{2},{x})}", """\lim_{x \to $target} x""")
        }
        for (target in listOf("0^-", "0 ^ { - }", "{0} ^ −", "0⁻", "0 - 0")) {
            assertPaste("{lim_left({x},{0},{x})}", """\lim_{x \rightarrow $target} x""")
        }
        for (target in listOf("""+\infty""", """{ + \infty }""", """{+}\infty""")) {
            assertPaste("{lim({x},{+\\infty},{x})}", """\lim_{x \to $target} x""")
        }
        assertPaste("{lim({x},{-2},{x})}", """\lim_{x \to -2} x""")
        assertPaste("{lim({x},{-\\infty},{x})}", """\lim_{x \to -\infty} x""")
    }

    @Test
    fun keepsGroupedAndLimitOperandsOnBothSidesOfAChain() {
        assertPaste("{system({<({0},{(x+1)+2})},{<({(x+1)+2},{4})})}", "0 < ({x+1})+2 < 4")
        val limit = "lim_right({x},{2},{x})"
        assertPaste("{system({<({0},{$limit})},{<=({$limit},{3})})}", """0 < \lim_{x \to 2^+} x \le 3""")
    }

    @Test
    fun rejectsOverBudgetInputsBeforeSerialization() {
        val deep = """\begin{matrix}""".repeat(150) + "1" + """\end{matrix}""".repeat(150)
        val log = "log_2(".repeat(80) + "x" + ")".repeat(80)
        val chain = "0<" + "x+".repeat(1100) + "1<3"
        for (text in listOf(deep, log, chain, "x^".repeat(200) + "2", "x/".repeat(100) + "x", "x".repeat(65_537))) {
            assertTrue(TextToAstParser.parse(text).isEmpty)
        }
    }

    @Test
    fun rejectsOversizedOrMalformedMatricesWithoutDroppingRows() {
        val wide = """\begin{matrix}1&2&3&4&5&6\end{matrix}"""
        val tall = """\begin{matrix}1\\2\\3\\4\\5\\6\end{matrix}"""
        for (text in listOf(wide, tall, "{mat({mat_row({1})},{2})}")) {
            assertFalse(ProtocolSerializer.validate(TextToAstParser.parse(text)) is InputValidation.Ready, text)
        }
    }

    @Test
    fun normalizesRepeatingDecimalsAndInfixModWithoutBreakingImplicitMul() {
        assertPaste("{frac({3},{9})+frac({6},{9})}", "0.(3) + 0.(6)")
        assertPaste("{frac({12},{99})+frac({1},{33})}", """0.\overline{12} + \frac{1}{33}""")
        assertPaste("{frac({111},{90})-frac({1},{30})}", """1.2\overline{3} - \frac{1}{30}""")
        assertPaste("{1.2(3)}", "1.2(3)")
        assertPaste("{mod({127},{11})}", """127 \bmod 11""")
    }

    @Test
    fun parsesBracedSubscriptsBracketIntegralsChainedFunctionsAndCommaIvps() {
        val sys = toProto("""\begin{cases} 3x_{1} - 2x_{2} = 3 \\ 2x_{1} + x_{2} = 5 \end{cases}""")
        assertTrue(sys.contains("x_1") && sys.contains("x_2") && !sys.contains("x_ 1"), sys)

        val subMul = toProto("""iz_1 + a_1b_1 + b_1i""")
        assertTrue(subMul.contains("z_1") && subMul.contains("a_1") && subMul.contains("b_1"), subMul)

        val bracketInt = toProto("""\int_{-1}^{2} [(x^2+x)-(2x^2-2)] \, dx""")
        assertTrue(bracketInt.startsWith("{integral_def(") && !bracketInt.contains("["), bracketInt)

        val chained = toProto("""\lim_{x \to 0} \frac{\ln\cos x}{x^2}""")
        assertTrue(chained.contains("ln({cos({x})})"), chained)

        val expTrig = toProto("""\lim_{x \to 0} (\cos x)^{1/\sin x}""")
        assertTrue(expTrig.contains("frac({1},{sin({x})})"), expTrig)

        val ivp = toProto("""y''=\frac{24}{x^{3}},\ y(1)=0,\ y'(1)=-12""")
        assertTrue(ivp.startsWith("{system(") && ivp.contains("derivation2_prime"), ivp)
    }

    @Test
    fun stopsImplicitFunctionArgBeforeTrailingParentheses() {
        assertEquals("{2 cos({x}) (cos({x})-1)}", toProto("""2\cos x(\cos x-1)"""))
        assertEquals("{2 (cos({frac({x},{2})}))^2 (1-sin({x}))}", toProto("""2\cos^2\frac{x}{2}(1-\sin x)"""))
        assertEquals("{sin({2(x+1)})}", toProto("""\sin 2(x+1)"""))
        assertEquals("{n ln({n}) (ln({ln({n})}))^2}", toProto("""n\ln n(\ln\ln n)^2"""))
    }

    @Test
    fun normalizesImplicitDerivativeEquationsPowersAndGreekDiffVars() {
        val imp = toProto("""\frac{d}{dx}(e^y - y - \ln x) = 0""")
        assertTrue(imp.startsWith("{derivation_diff({x},") && imp.contains("=0"), imp)

        val powDeriv = toProto("""\frac{d}{dx}\left(\frac{x^2-2}{2x^2+1}\right)^2""")
        assertTrue(powDeriv.startsWith("{derivation_diff({x},") && powDeriv.endsWith(")^2})}"), powDeriv)

        val greekDeriv = toProto("""\frac{d}{d\beta}\left(\sin\beta\right)""")
        assertEquals("{derivation_diff({β},{sin({β})})}", greekDeriv)

        val trigOde = toProto("""\tan x\,y'+y=\sec x""")
        assertTrue(trigOde.contains("tan({x})") && trigOde.contains("derivation_prime({y})"), trigOde)
        assertFalse(trigOde.contains("tan({x*derivation_prime"), trigOde)
    }

    private companion object {
        val MAT_CALL = Regex("""mat\(""")
    }
}
