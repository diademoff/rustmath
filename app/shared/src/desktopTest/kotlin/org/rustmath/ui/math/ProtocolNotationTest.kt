package org.rustmath.ui.math

import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.size
import androidx.compose.ui.ImageComposeScene
import androidx.compose.ui.InternalComposeUiApi
import androidx.compose.ui.Modifier
import androidx.compose.ui.graphics.Canvas
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.graphics.ImageBitmap
import androidx.compose.ui.layout.onGloballyPositioned
import androidx.compose.ui.platform.PlatformContext
import androidx.compose.ui.scene.CanvasLayersComposeScene
import androidx.compose.ui.semantics.SemanticsNode
import androidx.compose.ui.semantics.SemanticsOwner
import androidx.compose.ui.semantics.SemanticsProperties
import androidx.compose.ui.semantics.getOrNull
import androidx.compose.ui.unit.IntSize
import androidx.compose.ui.unit.dp
import androidx.compose.ui.unit.sp
import org.rustmath.export.LatexDisplayFormatter
import org.rustmath.model.AtomKindDto
import org.rustmath.model.DisplayNodeDto
import org.rustmath.model.DisplayNodeKindDto
import org.rustmath.model.DisplayNodeKindDto.Func
import org.rustmath.model.LocaleDto
import org.rustmath.model.RelOpDto
import org.rustmath.model.StackDelimDto
import org.rustmath.ui.ProvideAppLocale
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

@OptIn(InternalComposeUiApi::class)
class ProtocolNotationTest {
    private val x = DisplayNodeDto(DisplayNodeKindDto.Atom(AtomKindDto.SYMBOL, "x"))
    private val y = DisplayNodeDto(DisplayNodeKindDto.Atom(AtomKindDto.SYMBOL, "y"))
    private val zero = DisplayNodeDto(DisplayNodeKindDto.Atom(AtomKindDto.NUMBER, "0"))
    private val condition = DisplayNodeDto(DisplayNodeKindDto.Rel(RelOpDto.GT, x, zero))
    private fun call(name: String, vararg args: DisplayNodeDto) = DisplayNodeDto(Func(name, 0, args = args.toList()))
    private fun domain(letter: String) = call("set_in", x, call("set_$letter", zero))
    private fun tex(node: DisplayNodeDto) = LatexDisplayFormatter.node(node, LocaleDto.AR)

    @Test
    fun finiteSumGroupsTheEntireSummandInLatex() {
        fun sum(body: DisplayNodeDto) = DisplayNodeDto(DisplayNodeKindDto.Sigma("k", zero, y, body))
        val plus = DisplayNodeDto(DisplayNodeKindDto.Add(listOf(x, y)))
        assertEquals("\\sum_{k=0}^{y} \\left(x + y\\right)", tex(sum(plus)))
        assertEquals("\\sum_{k=0}^{y} x", tex(sum(x)))
    }

    @Test
    fun quantifiedMembershipStaysLeftToRightInArabic() {
        for ((letter, glyph) in listOf("N" to "ℕ", "Z" to "ℤ", "R" to "ℝ")) {
            assertEquals("x \\in \\mathbb{$letter}", tex(domain(letter)))
            assertEquals(listOf("x", "∈", glyph), rendered(domain(letter)))
        }
        val quantifiers = listOf(
            Triple("forall_rel", "∀", "\\forall"), Triple("exists_rel", "∃", "\\exists"),
            Triple("exists_uniq_rel", "∃!", "\\exists!"), Triple("nexists_rel", "∄", "\\nexists"),
        )
        for ((name, glyph, command) in quantifiers) {
            val expression = call(name, domain("Z"), condition)
            assertEquals("$command x \\in \\mathbb{Z}\\colon x > 0", tex(expression))
            assertEquals(listOf(glyph, "x", "∈", "ℤ", ":", "x", ">", "0"), rendered(expression))
        }
    }

    @Test
    fun extremaTupleAndEvaluationRetainTheListAndConditions() {
        val minimum = call("opt_min", call("set_list", x, y))
        val maximum = call("opt_max", domain("R"), y)
        val tuple = call("tuple_expr", minimum, maximum)
        val system = DisplayNodeDto(DisplayNodeKindDto.Stack(StackDelimDto.BRACE, listOf(condition, domain("N"))))
        val evaluation = call("eval_where", tuple, system)
        assertEquals("\\min\\left(x, y\\right)", tex(minimum))
        assertEquals("\\max_{x \\in \\mathbb{R}}\\left(y\\right)", tex(maximum))
        assertEquals("\\left(${tex(minimum)}, ${tex(maximum)}\\right)", tex(tuple))
        assertEquals("\\left.${tex(tuple)}\\right|_{${tex(system)}}", tex(evaluation))
        val tokens = rendered(evaluation)
        assertTrue(tokens.containsAll(listOf("min", "max", "ℝ", "ℕ", ">", "0")), tokens.toString())
        assertTrue(tokens.none { '_' in it }, tokens.toString())
        val builder = call("set_builder", domain("Z"), condition)
        val cardinality = call("card_set", builder)
        assertEquals("\\left|\\left\\{x \\in \\mathbb{Z} \\mid x > 0\\right\\}\\right|", tex(cardinality))
        assertEquals(listOf("{", "x", "∈", "ℤ", "∣", "x", ">", "0", "}"), rendered(cardinality))
        assertEquals("\\max\\left(${tex(builder)}\\right)", tex(call("opt_max", builder)))
    }

    @Test
    fun extremaKeepSimpleVariableAndInequalitySubscriptsInArabic() {
        val objective = DisplayNodeDto(DisplayNodeKindDto.Add(listOf(x, zero)))
        val maximum = call("opt_max", x, objective)
        val minimumPoint = call("opt_argmin", condition, objective)
        assertEquals("\\max_{x}\\left(x + 0\\right)", tex(maximum))
        assertEquals("\\operatorname*{arg\\,min}_{x > 0}\\left(x + 0\\right)", tex(minimumPoint))
        assertEquals(listOf("max", "x", "x", "+", "0"), rendered(maximum))
        assertEquals(listOf("arg min", "x", ">", "0", "x", "+", "0"), rendered(minimumPoint))
        val indexed = DisplayNodeDto(DisplayNodeKindDto.Sub(x, zero))
        val square = DisplayNodeDto(DisplayNodeKindDto.Pow(indexed, zero))
        assertEquals("\\max_{${tex(indexed)}}\\left(${tex(square)}\\right)", tex(call("opt_max", indexed, square)))
        val equality = DisplayNodeDto(DisplayNodeKindDto.Rel(RelOpDto.EQ, objective, y))
        assertEquals("\\max_{x + 0 = y}\\left(x\\right)", tex(call("opt_max", equality, x)))
    }

    @Test
    fun tallScriptsFitInsideTheMeasuredFormula() {
        for (lower in listOf(true, false)) {
            var measured = IntSize.Zero
            val scene = ImageComposeScene(width = 200, height = 180) {
                Box {
                    ScriptAttachLayout(
                        modifier = Modifier.onGloballyPositioned { measured = it.size },
                        subscript = if (lower) { { Box(Modifier.size(80.dp)) } } else null,
                        superscript = if (!lower) { { Box(Modifier.size(80.dp)) } } else null,
                    ) { Box(Modifier.size(12.dp)) }
                }
            }
            try {
                scene.render(nanoTime = 0L)
                assertTrue(measured.height >= 80, "subscript=$lower: $measured")
            } finally {
                scene.close()
            }
        }
    }

    @Test
    fun theRightOperandOfNestedSetDifferenceStaysGrouped() {
        val inner = call("set_diff", call("set_Z", zero), call("set_N", zero))
        val binder = call("set_in", x, call("set_diff", call("set_R", zero), inner))
        val minimum = call("opt_min", binder, x)
        assertEquals("\\min_{x \\in \\mathbb{R} \\setminus \\left(${tex(inner)}\\right)}\\left(x\\right)", tex(minimum))
        assertEquals(listOf("min", "x", "∈", "ℝ", "∖", "ℤ", "∖", "ℕ", "x"), rendered(minimum))
    }

    @Test
    fun setOperationsKeepBothOperandsAndTheirGroupingInArabic() {
        val interval = call("interval_cc", zero, y)
        val points = call("set_list", x, y)
        val reals = call("set_R", zero)
        val union = call("set_union", interval, points)
        val domain = call("set_inter", union, call("set_diff", reals, points))
        val inside = call("set_in", x, domain)
        assertEquals("\\left\\{x, y\\right\\}", tex(points))
        assertEquals("x \\in \\left([0, y] \\cup ${tex(points)}\\right) \\cap \\left(\\mathbb{R} \\setminus ${tex(points)}\\right)", tex(inside))
        assertEquals(
            listOf("x", "∈", "[", "0", ",", "y", "]", "∪", "{", "x", ",", "y", "}", "∩", "ℝ", "∖", "{", "x", ",", "y", "}"),
            rendered(inside),
        )
        val empty = call("set_empty", zero)
        assertEquals("x \\notin \\varnothing", tex(call("set_notin", x, empty)))
        assertEquals(listOf("x", "∉", "∅"), rendered(call("set_notin", x, empty)))
        val restricted = call("set_builder", x, condition)
        for ((name, glyph, command) in listOf(
            Triple("set_subset", "⊆", "\\subseteq"), Triple("set_supset", "⊇", "\\supseteq"),
        )) {
            val comparison = call(name, interval, restricted)
            assertEquals("[0, y] $command ${tex(restricted)}", tex(comparison))
            assertEquals(listOf("[", "0", ",", "y", "]", glyph, "{", "x", "∣", "x", ">", "0", "}"), rendered(comparison))
        }
    }

    @Test
    fun finiteListsAndNumberSetsDoNotLoseElementsOrRestrictions() {
        assertEquals(listOf("x", "∈", "ℚ"), rendered(domain("Q")))
        assertEquals(listOf("x", "∈", "ℤ²"), rendered(domain("Z2")))
        assertEquals(listOf("x", "∈", "ℤ", "≥0"), rendered(domain("Z0")))
        assertEquals("x \\in \\mathbb{Z}_{\\ge 0}", tex(domain("Z0")))
        val points = call("set_list", x, zero, y)
        assertEquals("x \\in \\left\\{x, 0, y\\right\\}", tex(call("set_in", x, points)))
        assertEquals("\\left|\\left\\{x, 0, y\\right\\}\\right|", tex(call("card_set", points)))
        assertEquals(listOf("{", "x", ",", "0", ",", "y", "}"), rendered(call("card_set", points)))
    }

    @Test
    fun logicKeepsTheScopeOfNegationImplicationAndQuantifiers() {
        val premise = call("exists_uniq_rel", x, condition)
        val negation = call("not_rel", condition)
        assertEquals("\\neg\\left(x > 0\\right)", tex(negation))
        assertEquals(listOf("¬", "x", ">", "0"), rendered(negation))
        for ((name, glyph, command) in listOf(
            Triple("and_rel", "∧", "\\land"), Triple("or_rel", "∨", "\\lor"),
            Triple("implies_rel", "⇒", "\\Rightarrow"), Triple("iff_rel", "⇔", "\\Leftrightarrow"),
        )) {
            val compound = call(name, premise, negation)
            assertEquals("\\left(\\exists! x\\colon x > 0\\right) $command ${tex(negation)}", tex(compound))
            assertEquals(listOf("∃!", "x", ":", "x", ">", "0", glyph, "¬", "x", ">", "0"), rendered(compound))
        }
        val either = call("or_rel", condition, negation)
        val both = call("and_rel", condition, either)
        assertEquals("x > 0 \\land \\left(${tex(either)}\\right)", tex(both))
        val implication = call("implies_rel", condition, condition)
        assertEquals("\\left(${tex(implication)}\\right) \\Rightarrow x > 0", tex(call("implies_rel", implication, condition)))
    }

    @Test
    fun allIntervalEndpointsAndPositiveInfinityRemainOrderedInRtl() {
        for ((suffix, left, right) in listOf(
            Triple("oo", "(", ")"), Triple("oc", "(", "]"), Triple("co", "[", ")"), Triple("cc", "[", "]"),
        )) {
            val membership = call("set_in", x, call("interval_$suffix", zero, y))
            assertEquals("x \\in ${left}0, y$right", tex(membership))
            assertEquals(listOf("x", "∈", left, "0", ",", "y", right), rendered(membership))
        }
        val infinity = DisplayNodeDto(DisplayNodeKindDto.Atom(AtomKindDto.CONST, "inf"))
        val positive = call("set_in", x, call("interval_oo", zero, infinity))
        val quantified = call("forall_rel", positive, condition)
        assertEquals("\\forall x \\in (0, +\\infty)\\colon x > 0", tex(quantified))
        assertEquals(listOf("∀", "x", "∈", "(", "0", ",", "+∞)", ":", "x", ">", "0"), rendered(quantified))
    }

    @Test
    fun planeAreaAndRestrictedExtremaPreserveTheirDomains() {
        val plane = call("set_in", x, call("set_R2", zero))
        assertEquals("x \\in \\mathbb{R}^{2}", tex(plane))
        assertEquals(listOf("x", "∈", "ℝ²"), rendered(plane))
        val area = call("area_of", call("set_builder", call("tuple_expr", x, y), condition))
        assertEquals("\\operatorname{Area}\\left(\\left\\{\\left(x, y\\right) \\mid x > 0\\right\\}\\right)", tex(area))
        assertEquals(listOf("Area", "{", "x", ",", "y", "∣", "x", ">", "0", "}"), rendered(area))

        val excluded = DisplayNodeDto(DisplayNodeKindDto.Mul(listOf(y, call("set_Z", zero))))
        val binder = call("set_in", x, call("set_diff", call("set_R", zero), excluded))
        assertEquals("x \\in \\mathbb{R} \\setminus y \\mathbb{Z}", tex(binder))
        assertEquals(listOf("x", "∈", "ℝ", "∖", "y", "ℤ"), rendered(binder))
        assertEquals("\\min_{${tex(binder)}}\\left(x\\right)", tex(call("opt_min", binder, x)))
        val system = DisplayNodeDto(DisplayNodeKindDto.Stack(StackDelimDto.BRACE, listOf(condition, domain("N"))))
        for ((op, constraint) in listOf("min" to system, "max" to binder)) {
            val expr = call("opt_arg$op", constraint, y)
            assertEquals("\\operatorname*{arg\\,$op}_{${tex(constraint)}}\\left(y\\right)", tex(expr))
            val tokens = rendered(expr)
            assertTrue("arg $op" in tokens && tokens.last() == "y" && tokens.none { '_' in it }, tokens.toString())
        }
    }

    @Test
    fun conditionalSumKeepsExclusionAndComparisonLeavesOrderingOpen() {
        val thirteen = DisplayNodeDto(DisplayNodeKindDto.Atom(AtomKindDto.NUMBER, "13"))
        val exclusion = call("not_divides", thirteen, x)
        assertEquals("13 \\nmid x", tex(exclusion))
        assertEquals(listOf("13", "∤", "x"), rendered(exclusion))
        val system = DisplayNodeDto(DisplayNodeKindDto.Stack(StackDelimDto.BRACE, listOf(condition, exclusion)))
        val sum = call("sum_cond", system, x)
        assertEquals("\\sum_{\\begin{cases}x > 0 \\\\ 13 \\nmid x\\end{cases}} \\left(x\\right)", tex(sum))
        val tokens = rendered(sum)
        assertTrue(tokens.containsAll(listOf("Σ", "13", "∤", ">")) && tokens.last() == "x", tokens.toString())
        for (name in listOf("compare", "compare_real")) {
            val comparison = call(name, x, y)
            assertEquals("x \\mathrel{?} y", tex(comparison))
            assertEquals(listOf("x", "?", "y"), rendered(comparison))
        }
    }

    @Test
    fun malformedAndDecoratedFunctionsKeepTheirHeadsAndArguments() {
        val decorated = Func("set_list", 0, base = zero, exp = y, args = listOf(x, y))
        val malformed = listOf(
            call("set_in", x, call("set_Z", y)), call("set_N", zero, y),
            call("opt_min", DisplayNodeDto(decorated)), call("opt_max", x, y),
            call("opt_max", x, DisplayNodeDto(DisplayNodeKindDto.Add(listOf(y, zero)))),
            call("opt_min", DisplayNodeDto(DisplayNodeKindDto.Sub(x, zero)), y),
            call("opt_argmax", x, DisplayNodeDto(DisplayNodeKindDto.Frac(x, y))),
            call("tuple_expr", y), call("eval_where", x, condition, y),
            call("forall_rel", zero, y), call("card_set", call("set_builder", y)),
            DisplayNodeDto(Func("exists_rel", order = 1, args = listOf(x, y))),
            call("set_R2", y), call("set_in", x, call("interval_oc", y)),
            call("interval_cc", x, zero, y), call("set_diff", y), call("not_divides", x, zero, y),
            call("opt_argmin", x, y), call("opt_argmax", call("set_list", y)),
            call("sum_cond", y, x), call("area_of", call("tuple_expr", x, y)), call("compare", x, y, zero),
            call("set_empty", y), call("set_union", y), call("set_inter", x, y, zero),
            call("set_notin", x, call("set_empty", y)), call("set_subset", y),
            call("iff_rel", y), call("not_rel", condition, y), call("and_rel", x, y, zero),
            DisplayNodeDto(Func("implies_rel", order = 1, args = listOf(x, y))),
            DisplayNodeDto(Func("interval_oo", order = 0, exp = y, args = listOf(x, zero))),
        )
        for (expr in malformed) {
            val head = (expr.node as Func).name
            val latex = tex(expr)
            assertTrue("\\operatorname{${LatexDisplayFormatter.escape(head)}}" in latex && "y" in latex, latex)
            val tokens = rendered(expr)
            assertTrue(tokens.any { it.startsWith(head) } && "y" in tokens, tokens.toString())
        }
        assertTrue("_{0}^{y}\\left(x, y\\right)" in tex(call("opt_min", DisplayNodeDto(decorated))))
    }

    // Compare physical glyph positions, not composition order: a reversed RTL row must fail.
    private fun rendered(node: DisplayNodeDto): List<String> {
        lateinit var owner: SemanticsOwner
        val platform = object : PlatformContext by PlatformContext.Empty {
            override val semanticsOwnerListener = object : PlatformContext.SemanticsOwnerListener {
                override fun onSemanticsOwnerAppended(semanticsOwner: SemanticsOwner) { owner = semanticsOwner }
                override fun onSemanticsOwnerRemoved(semanticsOwner: SemanticsOwner) = Unit
                override fun onSemanticsChange(semanticsOwner: SemanticsOwner) = Unit
                override fun onLayoutChange(semanticsOwner: SemanticsOwner, semanticsNodeId: Int) = Unit
            }
        }
        val size = IntSize(900, 240)
        val scene = CanvasLayersComposeScene(size = size, platformContext = platform)
        try {
            scene.setContent {
                ProvideAppLocale(LocaleDto.AR) { DisplayFormulaView(node, 20.sp, Color.Black) }
            }
            scene.render(Canvas(ImageBitmap(size.width, size.height)), 0L)
            val tokens = mutableListOf<Pair<Float, String>>()
            fun collect(item: SemanticsNode) {
                item.config.getOrNull(SemanticsProperties.Text)?.forEach {
                    tokens += item.boundsInRoot.left to it.text.trim()
                }
                item.children.forEach(::collect)
            }
            collect(owner.rootSemanticsNode)
            return tokens.sortedBy { it.first }.map { it.second }
        } finally {
            scene.close()
        }
    }
}
