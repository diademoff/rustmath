package org.rustmath.editor

import androidx.compose.foundation.background
import androidx.compose.foundation.layout.Box
import androidx.compose.runtime.CompositionLocalProvider
import androidx.compose.ui.ImageComposeScene
import androidx.compose.ui.Modifier
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.layout.onGloballyPositioned
import androidx.compose.ui.text.TextStyle
import androidx.compose.ui.unit.Density
import androidx.compose.ui.unit.IntSize
import androidx.compose.ui.unit.sp
import org.rustmath.model.AtomKindDto
import org.rustmath.model.BinomKindDto
import org.rustmath.model.DelimKindDto
import org.rustmath.model.DisplayNodeDto
import org.rustmath.model.DisplayNodeKindDto
import org.rustmath.model.EndpointDto
import org.rustmath.model.IntervalItemDto
import org.rustmath.model.LimitDirDto
import org.rustmath.model.LocaleDto
import org.rustmath.model.MatrixDelimDto
import org.rustmath.model.RelOpDto
import org.rustmath.model.StackDelimDto
import org.rustmath.model.TextSpanDto
import org.rustmath.model.UnaryOpDto
import org.rustmath.ui.math.DisplayFormulaView
import org.rustmath.ui.math.LocalFormulaLocale
import org.rustmath.ui.math.MathNotation
import org.rustmath.ui.math.TextSpansView
import org.rustmath.ui.math.displayFuncLabel
import org.rustmath.ui.theme.RustMathTheme
import org.rustmath.ui.theme.ThemeMode
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class DisplayFormulaRenderTest {
    private fun atom(text: String = "x") =
        DisplayNodeDto(DisplayNodeKindDto.Atom(AtomKindDto.SYMBOL, text))

    private fun number(text: String = "1") =
        DisplayNodeDto(DisplayNodeKindDto.Atom(AtomKindDto.NUMBER, text))
    private fun render(node: DisplayNodeDto, locale: LocaleDto): IntSize {
        var size = IntSize.Zero
        val scene = ImageComposeScene(width = 1200, height = 800, density = Density(2f)) {
            RustMathTheme(themeMode = ThemeMode.LIGHT) {
                CompositionLocalProvider(LocalFormulaLocale provides locale) {
                    Box(
                        modifier = Modifier
                            .background(Color.White)
                            .onGloballyPositioned { size = it.size },
                    ) {
                        DisplayFormulaView(node = node, fontSize = 28.sp, textColor = Color.Black)
                    }
                }
            }
        }
        try {
            scene.render(nanoTime = 0L)
        } finally {
            scene.close()
        }
        return size
    }

    private fun renderSpans(spans: List<TextSpanDto>, locale: LocaleDto): IntSize {
        var size = IntSize.Zero
        val scene = ImageComposeScene(width = 1200, height = 800, density = Density(2f)) {
            RustMathTheme(themeMode = ThemeMode.LIGHT) {
                CompositionLocalProvider(LocalFormulaLocale provides locale) {
                    Box(
                        modifier = Modifier
                            .background(Color.White)
                            .onGloballyPositioned { size = it.size },
                    ) {
                        TextSpansView(
                            spans = spans,
                            textStyle = TextStyle(fontSize = 16.sp),
                            mathFontSize = 24.sp,
                            textColor = Color.Black,
                        )
                    }
                }
            }
        }
        try {
            scene.render(nanoTime = 0L)
        } finally {
            scene.close()
        }
        return size
    }

    private fun assertRendered(node: DisplayNodeDto, expected: String) {
        for (locale in listOf(LocaleDto.RU, LocaleDto.EN)) {
            val size = render(node, locale)
            assertTrue(
                size.width > 0 && size.height > 0,
                "$expected must render in $locale with non-zero bounds, got $size",
            )
        }
    }

    private fun allKinds(): List<Pair<String, DisplayNodeDto>> {
        val intervalItem = IntervalItemDto(
            lower = EndpointDto.Finite(atom("a"), inclusive = true),
            upper = EndpointDto.PosInf,
        )
        return listOf(
            "atom" to atom("x"),
            "sub" to DisplayNodeDto(DisplayNodeKindDto.Sub(atom("x"), number("2"))),
            "unary" to DisplayNodeDto(DisplayNodeKindDto.Unary(UnaryOpDto.NEG, atom("x"))),
            "plus_minus" to DisplayNodeDto(DisplayNodeKindDto.PlusMinus(atom("x"), number("1"))),
            "add" to DisplayNodeDto(
                DisplayNodeKindDto.Add(listOf(atom("x"), DisplayNodeDto(DisplayNodeKindDto.Unary(UnaryOpDto.NEG, number("1"))))),
            ),
            "mul" to DisplayNodeDto(DisplayNodeKindDto.Mul(listOf(number("2"), atom("x")))),
            "frac" to DisplayNodeDto(DisplayNodeKindDto.Frac(number("1"), atom("x"))),
            "pow" to DisplayNodeDto(DisplayNodeKindDto.Pow(atom("x"), number("2"))),
            "root" to DisplayNodeDto(DisplayNodeKindDto.Root(number("3"), atom("x"))),
            "delimited" to DisplayNodeDto(DisplayNodeKindDto.Delimited(DelimKindDto.PAREN, atom("x"))),
            "func" to DisplayNodeDto(DisplayNodeKindDto.Func("tan", 0, null, null, listOf(atom("x")))),
            "deriv" to DisplayNodeDto(DisplayNodeKindDto.Deriv(2, "x", atom("x"))),
            "prime" to DisplayNodeDto(DisplayNodeKindDto.Prime(1, atom("y"))),
            "limit" to DisplayNodeDto(DisplayNodeKindDto.Limit("x", number("0"), LimitDirDto.BOTH, atom("x"))),
            "integral" to DisplayNodeDto(DisplayNodeKindDto.Integral(number("0"), number("1"), atom("x"), "x")),
            "eval_bar" to DisplayNodeDto(DisplayNodeKindDto.EvalBar(atom("x"), "x", number("0"), number("1"))),
            "sigma" to DisplayNodeDto(DisplayNodeKindDto.Sigma("k", number("1"), number("3"), atom("k"))),
            "matrix" to DisplayNodeDto(
                DisplayNodeKindDto.Matrix(
                    MatrixDelimDto.BRACKET,
                    null,
                    listOf(listOf(number("1"), number("0")), listOf(number("0"), number("1"))),
                ),
            ),
            "stack" to DisplayNodeDto(DisplayNodeKindDto.Stack(StackDelimDto.BRACE, listOf(atom("x"), number("1")))),
            "interval_set" to DisplayNodeDto(DisplayNodeKindDto.IntervalSet(listOf(intervalItem))),
            "binom" to DisplayNodeDto(DisplayNodeKindDto.Binom(BinomKindDto.CHOOSE, number("5"), number("2"))),
            "rel" to DisplayNodeDto(DisplayNodeKindDto.Rel(RelOpDto.EQ, atom("x"), number("1"))),
        )
    }

    @Test
    fun allTwentyTwoNodeKindsRenderWithoutExceptions() {
        val kinds = allKinds()
        assertEquals(22, kinds.size)
        kinds.forEach { (name, node) -> assertRendered(node, name) }
    }

    @Test
    fun mathNotationLocalizesFunctionHeadsAndRealImaginaryParts() {
        assertEquals("tg", MathNotation.displayFuncHead("tan", LocaleDto.RU).base)
        assertEquals("tan", MathNotation.displayFuncHead("tan", LocaleDto.EN).base)
        assertEquals("Re", MathNotation.displayFuncHead("re", LocaleDto.RU).base)
        assertEquals("Re", MathNotation.displayFuncHead("real", LocaleDto.EN).base)
        assertEquals("Im", MathNotation.displayFuncHead("im", LocaleDto.RU).base)
        assertEquals("Im", MathNotation.displayFuncHead("imag", LocaleDto.EN).base)
        assertEquals("y'", displayFuncLabel("y", 1, LocaleDto.RU).base)

        val odeValue = DisplayNodeDto(DisplayNodeKindDto.Func("y", 1, null, null, listOf(number("0"))))
        assertRendered(odeValue, "y'(0)")
    }

    @Test
    fun funcHeadWithBaseAndExponentRendersInBothLocales() {
        val logBase = DisplayNodeDto(
            DisplayNodeKindDto.Func("log", 0, base = number("2"), exp = null, args = listOf(atom("x"))),
        )
        val powerHead = DisplayNodeDto(
            DisplayNodeKindDto.Func("sin", 0, base = null, exp = number("2"), args = listOf(atom("x"))),
        )
        assertRendered(logBase, "log_2(x)")
        assertRendered(powerHead, "sin^2(x)")
    }

    @Test
    fun textSpansViewRendersMixedProseAndMathInBothLocales() {
        val spans = listOf(
            TextSpanDto.Text("Solve"),
            TextSpanDto.Math(DisplayNodeDto(DisplayNodeKindDto.Frac(number("1"), atom("x")))),
            TextSpanDto.Text("and"),
            TextSpanDto.Math(DisplayNodeDto(DisplayNodeKindDto.Pow(atom("x"), number("2")))),
            TextSpanDto.Text("over"),
            TextSpanDto.Math(
                DisplayNodeDto(
                    DisplayNodeKindDto.IntervalSet(
                        listOf(
                            IntervalItemDto(
                                lower = EndpointDto.NegInf,
                                upper = EndpointDto.PosInf,
                            ),
                        ),
                    ),
                ),
            ),
        )
        for (locale in listOf(LocaleDto.RU, LocaleDto.EN)) {
            val size = renderSpans(spans, locale)
            assertTrue(size.width > 0 && size.height > 0, "mixed spans must render in $locale, got $size")
        }
    }

    @Test
    fun matrixWithAugmentedColumnAndBarDelimiterRendersNonZeroBounds() {
        val matrix = DisplayNodeDto(
            DisplayNodeKindDto.Matrix(
                delim = MatrixDelimDto.BAR,
                augmentedCol = 2,
                rows = listOf(
                    listOf(number("1"), number("0"), number("1")),
                    listOf(number("0"), number("1"), number("2")),
                ),
            ),
        )
        for (locale in listOf(LocaleDto.RU, LocaleDto.EN)) {
            val size = render(matrix, locale)
            assertTrue(size.width > 0 && size.height > 0, "augmented matrix must render in $locale, got $size")
        }
    }

    @Test
    fun subVariantsRenderInBothLocales() {
        val extras = listOf(
            "pm" to DisplayNodeDto(DisplayNodeKindDto.Unary(UnaryOpDto.PLUS_MINUS, atom("x"))),
            "fact" to DisplayNodeDto(DisplayNodeKindDto.Unary(UnaryOpDto.FACTORIAL, atom("n"))),
            "bar" to DisplayNodeDto(DisplayNodeKindDto.Unary(UnaryOpDto.OVERLINE, atom("z"))),
            "abs" to DisplayNodeDto(DisplayNodeKindDto.Delimited(DelimKindDto.ABS, atom("x"))),
            "sqrt" to DisplayNodeDto(DisplayNodeKindDto.Root(null, atom("x"))),
            "stack_br" to DisplayNodeDto(DisplayNodeKindDto.Stack(StackDelimDto.BRACKET, listOf(atom("a"), atom("b")))),
            "stack_none" to DisplayNodeDto(DisplayNodeKindDto.Stack(StackDelimDto.NONE, listOf(atom("a"), atom("b")))),
            "mul_nums" to DisplayNodeDto(DisplayNodeKindDto.Mul(listOf(number("2"), number("3")))),
        )
        for (locale in listOf(LocaleDto.RU, LocaleDto.EN)) {
            for ((name, node) in extras) {
                val size = render(node, locale)
                assertTrue(size.width > 0 && size.height > 0, "$name must render in $locale, got $size")
            }
        }
    }
}
