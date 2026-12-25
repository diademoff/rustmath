package org.rustmath.editor.io

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNull
import kotlin.test.assertTrue

class LatexAlgebraNormalizerTest {
    private fun toProto(latex: String): String =
        ProtocolSerializer.serialize(TextToAstParser.parse(latex))

    @Test
    fun parsesMultiBindingEvalAtAndTrailingAssignments() {
        assertEquals(
            "{function({eval_at},{3a b},{a},{1},{b},{2})}",
            toProto("""\left.3ab\right|_{a=1,b=2}"""),
        )
        val bigg = toProto("""\left((4x-5y)+(-x+y)\right)\bigg|_{x=5, y=4, m=\frac{2}{3}}""")
        assertTrue(bigg.startsWith("{function({eval_at},") && bigg.contains(",{x},{5},{y},{4},{m},{frac({2},{3})})}"), bigg)
        val trailing = toProto("""x^{\frac{2}{3}}+y^0, x=8, y=32""")
        assertEquals("{function({eval_at},{x^(frac({2},{3}))+y^0},{x},{8},{y},{32})}", trailing)
    }

    @Test
    fun parsesUnbracedAdjacentPowersAndMonomialDivisors() {
        assertEquals("{a^m b^n}", toProto("""a^mb^n"""))
        assertEquals("{5a^m b^n c/(-6a^3 b^4 c)}", toProto("""5a^mb^nc \div (-6a^3b^4c)"""))
        assertEquals("{(a^m b^n)^x}", toProto("""\left(a^mb^n\right)^x"""))
        assertNull(LatexBoundaries.pasteHint("""4\sqrt{6}\div 2\sqrt{3}"""))
        assertEquals("{4 root2({6})/(2 root2({3}))}", toProto("""4\sqrt{6}\div 2\sqrt{3}"""))
        assertNull(LatexBoundaries.pasteHint("""10\sqrt{-36} \div 5\sqrt{-4}"""))
        assertEquals("{10 root2({-36})/(5 root2({-4}))}", toProto("""10\sqrt{-36} \div 5\sqrt{-4}"""))
    }

    @Test
    fun parsesPolyDegPolyRemChainEqAndRootSetEq() {
        assertEquals("{function({poly_deg},{x^3+x^2+x})}", toProto("""\deg\left(x^3+x^2+x\right)"""))
        assertEquals(
            "{function({poly_deg},{a^3+a^2-a b^3},{a},{b})}",
            toProto("""\left(\deg_{a}\left(a^3+a^2-ab^3\right),\deg_{b}\left(a^3+a^2-ab^3\right)\right)"""),
        )
        assertEquals("{function({poly_rem},{x^2-2x+3},{x-1})}", toProto("""\operatorname{rem}(x^2-2x+3,\,x-1)"""))
        assertEquals(
            "{function({chain_eq},{x_1-3},{x_2-x_1},{x_3-x_2},{11-x_3})}",
            toProto("""x_1-3=x_2-x_1=x_3-x_2=11-x_3"""),
        )
        assertEquals(
            "{function({set_eq},{x},{x^2+x-6},{0},{2},{-3})}",
            toProto("""\{2,-3\} = \{x \mid x^2+x-6=0\}"""),
        )
        assertEquals(
            "{function({set_eq},{x},{x^2-4x-5},{0},{1},{5})}",
            toProto("""\{1,5\} = \{x \mid x^2-4x-5=0\}"""),
        )
    }
}
