package org.rustmath.editor.io

import kotlin.test.Test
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
}
