package org.rustmath.editor.io

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class LatexCompetitionNormalizerTest {
    private fun toProto(latex: String): String =
        ProtocolSerializer.serialize(TextToAstParser.parse(latex))

    @Test
    fun parsesNestedAbsAndNestedLogBase() {
        val absProto = toProto("""|3 - |x - 2|| \le 1""")
        assertTrue(absProto.contains("abs({3-abs({x-2})})"), absProto)

        val logProto = toProto("""\log_{\log_{1/2} x}\left(\log_{1/7} x\right)>0""")
        assertTrue(logProto.contains("log({log(") && !logProto.contains("\\log"), logProto)
    }

    @Test
    fun parsesOptimizationQuantifiersSetsAndCardinality() {
        val opt = toProto("""\max_{x\in[-2,6]}\left(x^3-9x^2+15x+1\right)""")
        assertTrue(opt.contains("function({opt_max},"), opt)
        assertTrue(opt.contains("function({interval_cc},"), opt)

        val quant = toProto("""\forall x\in(0,\infty) \mid \ mx^2-4x+3m+1>0""")
        assertTrue(quant.contains("function({forall_rel},"), quant)

        val card = toProto("""\#\{x\in\mathbb{R} \mid (1+a)x^2+3ax-1=0\}=1""")
        assertTrue(card.contains("function({card_set},") && card.contains("function({set_builder},"), card)

        val sub = toProto("""\left\{x\mid\frac{a-1}{x+6}=\frac{2x+7}{(x+2)^2-x-22}\right\}\subseteq(-\infty,0]""")
        assertTrue(sub.contains("function({set_subset},") && sub.contains("function({interval_oc},"), sub)

        val mm = toProto("""\max(5a - 1, |2a|) = (\min(5a - 1, |2a|))^2""")
        assertTrue(mm.contains("function({max2},") && mm.contains("function({min2},"), mm)

        val trailing = toProto("""\begin{cases}x>0\\y>0\\x^2+xy-6y^2=0\end{cases},\frac{x+y}{x-y}""")
        assertTrue(trailing.contains("function({eval_where},") && trailing.contains("system("), trailing)

        val colonQuant = toProto("""b\in\mathbb{N} \colon \ \forall x<0,\ \forall y<0,\ xy-b>0 \Rightarrow x+y+3\ne 0""")
        assertTrue(colonQuant.contains("function({and_rel},") && colonQuant.contains("function({forall_rel},"), colonQuant)

        val subDigit = toProto("""\left|\left\{(d_1,d_2)\in\{1,2\}\times\{0,1\}^2 \mid \sum_{i=1}^{2}d_i10^{2-i}\equiv 0\pmod{4}\right\}\right|""")
        assertTrue(subDigit.contains("sigma_def({i},{1},{2},{d_i 10^(2-i)})"), subDigit)
    }

    @Test
    fun preservesMultiDigitLogBasesAndLargeSubscripts() {
        val compLog = toProto("""\forall x > 0 \mid \log_{10}(x) + \log_{2014}(x) > 0""")
        assertEquals(
            "{function({forall_rel},{x>0},{log({x},{10})+log({x},{2014})>0})}",
            compLog,
        )

        val largeSub = toProto("""a_{9998} + \log_{2014} a_{9998}""")
        assertEquals("{a_9998+log({a_9998},{2014})}", largeSub)
        assertFalse(largeSub.contains("a_9 998"), largeSub)

        val compSub = toProto("""\forall x \in \mathbb{R} \mid x = a_{9998}""")
        assertTrue(compSub.contains("x=a_9998") && !compSub.contains("a_9 998"), compSub)

        assertEquals("{log({x},{10})}", toProto("""\log_10(x)"""))
        assertEquals("{log({x},{2014})}", toProto("""\log_2014 x"""))
        assertEquals("{log({8},{2})}", toProto("""\log_28"""))
    }

    @Test
    fun rewritesOperatornameLenToLengthOf() {
        val withSet = toProto("""\operatorname{len}(\{x \in \mathbb{R} \mid |x - a| \le 2\}) = 4""")
        assertEquals(
            "{function({length_of},{function({set_builder},{function({set_in},{x},{function({set_R},{0})})},{abs({x-a})<=2})})=4}",
            withSet,
        )
        assertFalse(withSet.contains("\\e"), withSet)

        assertEquals("{function({length_of},{S})=3}", toProto("""\operatorname{len}(S) = 3"""))
    }

    @Test
    fun rewritesTopLevelAndCasesRelationalImplicationsWithoutChainedIneqMangling() {
        val imp = toProto("""x + 1 - 3a > 0 \Rightarrow 2x + a > 0""")
        assertEquals("{function({implies_rel},{x+1-3a>0},{2x+a>0})}", imp)

        val casesImp = toProto(
            """\begin{cases} u + v = 1 \\ (|u|>|v|\Rightarrow u>0)\land(|u|<|v|\Rightarrow v>0) \end{cases}""",
        )
        assertEquals(
            "{system({=({u+v},{1})},{function({and_rel},{function({implies_rel},{abs({u})>abs({v})},{u>0})},{function({implies_rel},{abs({u})<abs({v})},{v>0})})})}",
            casesImp,
        )

        val standaloneConj = toProto("""(|u|>|v|\Rightarrow u>0)\land(|u|<|v|\Rightarrow v>0)""")
        assertEquals(
            "{function({and_rel},{function({implies_rel},{abs({u})>abs({v})},{u>0})},{function({implies_rel},{abs({u})<abs({v})},{v>0})})}",
            standaloneConj,
        )

        // Plain conjunction/disjunction inequalities preserve existing system/union_ineq behavior.
        assertEquals("{system({>({x},{1})},{<({x},{5})})}", toProto("""x > 1 \land x < 5"""))
        assertEquals("{function({union_ineq},{<({x},{1})},{>({x},{5})})}", toProto("""x < 1 \lor x > 5"""))
    }

    @Test
    fun parsesMultiVarQuantifierBindersWithMidAndConditionalProducts() {
        val existsNeg = toProto("""\exists x<0,\ y<0 \mid \begin{cases} 2ax + y = 1 \\ x + 2y > a \end{cases}""")
        assertEquals(
            "{function({exists_rel},{x<0},{function({exists_rel},{y<0},{system({=({2a x+y},{1})},{>({x+2y},{a})})})})}",
            existsNeg,
        )

        val forallPos = toProto("""\forall\, x>0,\ y>0 \mid |2y + ax| - ax \le 2 \implies |2x - ay| + ay \le 2""")
        assertEquals(
            "{function({forall_rel},{x>0},{function({forall_rel},{y>0},{function({implies_rel},{abs({2y+a x})-a x<=2},{abs({2x-a y})+a y<=2})})})}",
            forallPos,
        )

        val nexistsPair = toProto("""a > 0 \land \nexists x, y \in \mathbb{R} \mid \begin{cases} 2x + y = a \\ x - y = 1 \end{cases}""")
        assertEquals(
            "{function({and_rel},{a>0},{function({nexists_rel},{function({set_in},{function({tuple_expr},{x},{y})},{function({set_R2},{0})})},{system({=({2x+y},{a})},{=({x-y},{1})})})})}",
            nexistsPair,
        )

        val existsPair = toProto("""a \in \mathbb{R} \land \exists x, y \in \mathbb{R} \mid \begin{cases} x^2 + y^2 = a \\ x + y = 1 \end{cases}""")
        assertEquals(
            "{function({and_rel},{function({set_in},{a},{function({set_R},{0})})},{function({exists_rel},{function({set_in},{function({tuple_expr},{x},{y})},{function({set_R2},{0})})},{system({=({x^2+y^2},{a})},{=({x+y},{1})})})})}",
            existsPair,
        )

        val prodCond = toProto("""\prod_{x \in \mathbb{R} \mid x^2 - 5x + 6 = 0} x""")
        assertEquals(
            "{function({prod_cond},{function({set_builder},{function({set_in},{x},{function({set_R},{0})})},{x^2-5x+6=0})},{x})}",
            prodCond,
        )
    }

    @Test
    fun parsesInfixDivisibilityAndExprMidCondition() {
        assertEquals(
            "{function({divides},{x-5},{7x^2-5x+k})}",
            toProto("""(x-5)\mid(7x^2-5x+k)"""),
        )

        assertEquals(
            "{function({sum_cond},{system({function({set_in},{n},{function({set_N},{0})})},{function({divides},{n},{3920})})},{n})}",
            toProto("""\sum_{\substack{n \in \mathbb{N} \\ n \mid 3920}} n"""),
        )

        assertEquals(
            "{function({eval_where},{(tan({2α}))^2},{sin({α})=-frac({2},{root2({11})})})}",
            toProto("""\tan^2(2\alpha) \mid \sin\alpha = -2/\sqrt{11}"""),
        )

        assertEquals(
            "{function({and_rel},{function({divides},{a},{b})},{function({divides},{b},{c})})}",
            toProto("""a \mid b \land b \mid c"""),
        )

        assertEquals(
            "{function({forall_rel},{function({set_in},{n},{function({set_N},{0})})},{function({divides},{6},{n^3-n})})}",
            toProto("""\forall n \in \mathbb{N},\ 6 \mid (n^3 - n)"""),
        )

        val multiBare = toProto("""\exists x_1,x_2,y_1,y_2\;\begin{cases}x_1<x_2\\y_1<y_2\end{cases}""")
        assertEquals(
            "{function({exists_rel},{x_1},{function({exists_rel},{x_2},{function({exists_rel},{y_1},{function({exists_rel},{y_2},{system({<({x_1},{x_2})},{<({y_1},{y_2})})})})})})}",
            multiBare,
        )
    }
}
