package org.rustmath.editor.io

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class LatexAssumptionsNormalizerTest {
    private fun toProto(latex: String): String =
        ProtocolSerializer.serialize(TextToAstParser.parse(latex))

    @Test
    fun normalizesCompareSeparators() {
        assertEquals(
            "{function({compare_real},{2},{root2({3})})}",
            toProto("""2 \text{ или } \sqrt{3}"""),
        )
        assertEquals(
            "{function({compare_real},{root2({7})},{3})}",
            toProto("""\sqrt{7} \mathrel{?} 3"""),
        )
    }

    @Test
    fun normalizesTrailingDomainAssumptionsIntoSystem() {
        val radical = toProto("""\sqrt[4]{162a^6}, a \ge 0""")
        assertTrue(radical.startsWith("{system({root({4},"), radical)
        assertTrue(radical.contains(">="), radical)

        val chained = toProto("""\log_{x}10-0.5\log_{a}10>0,\quad 0<a<1""")
        assertTrue(chained.startsWith("{system("), chained)
        assertTrue(chained.contains("<({0},{a})") && chained.contains("<({a},{1})"), chained)

        val sysWithCond = toProto("""\begin{cases} x^3+y^3=9a^3 \\ x^2y+xy^2=6a^3 \end{cases},\ a\ne 0""")
        assertTrue(sysWithCond.startsWith("{system("), sysWithCond)
        assertTrue(sysWithCond.contains("!=") || sysWithCond.contains("<>"), sysWithCond)
    }

    @Test
    fun normalizesHigherOrderAndBareEvalAtWithDoubleBar() {
        val d1 = toProto("""\left.\frac{d}{dx}(\sin 4x \cos 4x)\right\|_{x=\pi/3}""")
        assertTrue(d1.startsWith("{function({eval_at},{derivation_diff({x},"), d1)

        val d2 = toProto("""\left.\frac{d^2}{dx^2}(x^2 \ln x+\cos 2x)\right\|_{x=1}""")
        assertTrue(d2.startsWith("{function({eval_at},{nderivation_diff({x},{2},"), d2)

        val bare = toProto("""\left.(a-\sqrt{a}+1)(\sqrt{a}+1)\right|_{a=5}""")
        assertTrue(bare.startsWith("{function({eval_at},"), bare)
    }

    @Test
    fun normalizesBracketArrayDisjunctionToUnionIneq() {
        val union = toProto("""\left[\begin{array}{l} x < 3 \\ x > 2 \end{array}\right.""")
        assertTrue(union.startsWith("{function({union_ineq},"), union)
        assertTrue(union.contains("<({x},{3})") && union.contains(">({x},{2})"), union)
    }
}
