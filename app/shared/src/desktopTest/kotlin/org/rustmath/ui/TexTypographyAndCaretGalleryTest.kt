package org.rustmath.ui

import androidx.compose.foundation.background
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.padding
import androidx.compose.ui.ImageComposeScene
import androidx.compose.ui.Modifier
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.layout.onGloballyPositioned
import androidx.compose.ui.unit.Density
import androidx.compose.ui.unit.IntSize
import androidx.compose.ui.unit.dp
import androidx.compose.ui.unit.sp
import org.rustmath.editor.headless.HeadlessEditorSession
import org.rustmath.editor.io.TextToAstParser
import org.rustmath.editor.model.BinomKind
import org.rustmath.editor.model.Cursor
import org.rustmath.editor.model.LimitDirection
import org.rustmath.editor.model.MathNode
import org.rustmath.editor.model.RowNode
import org.rustmath.editor.model.Selection
import org.rustmath.editor.model.SlotPath
import org.rustmath.editor.model.digitToken
import org.rustmath.editor.model.opToken
import org.rustmath.editor.model.varToken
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
import org.rustmath.model.UnaryOpDto
import org.rustmath.ui.math.CaretMap
import org.rustmath.ui.math.DisplayFormulaView
import org.rustmath.ui.math.MathFormulaView
import org.rustmath.ui.theme.RustMathTheme
import org.rustmath.ui.theme.ThemeMode
import kotlin.math.abs
import kotlin.test.Test
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

/**
 * Headless Skia visual and caret-geometry regression gallery verifying:
 * 1. Main-row caret stays anchored strictly on [MathAxis] after exiting `Sup` and `Sub` scripts.
 * 2. Script-slot carets are properly raised (superscript) or lowered (subscript) relative to main axis.
 * 3. 30+ real nested formulas render cleanly with bundled KaTeX fonts and TeX vector glyphs in
 *    both [MathFormulaView] and [DisplayFormulaView] (EN and RU locales).
 */
class TexTypographyAndCaretGalleryTest {
    private fun renderEditable(
        root: RowNode,
        selection: Selection = Selection(),
        locale: LocaleDto = LocaleDto.EN,
    ): Pair<CaretMap, ByteArray> {
        val caretMap = CaretMap()
        var measured = IntSize.Zero
        val scene = ImageComposeScene(width = 900, height = 360, density = Density(2f)) {
            RustMathTheme(themeMode = ThemeMode.LIGHT) {
                Box(
                    modifier = Modifier
                        .background(Color.White)
                        .padding(16.dp)
                        .onGloballyPositioned { measured = it.size },
                ) {
                    MathFormulaView(
                        root = root,
                        baseFontSize = 28.sp,
                        textColor = Color.Black,
                        editable = true,
                        selection = selection,
                        caretMap = caretMap,
                        locale = locale,
                    )
                }
            }
        }
        val bytes = try {
            // Render twice so CaretMap layout/position callbacks settle before inspection.
            scene.render(nanoTime = 0L)
            val image = scene.render(nanoTime = 16_000_000L)
            assertTrue(image.width > 0 && image.height > 0, "Editable Skia render failed")
            image.encodeToData()?.bytes ?: ByteArray(0)
        } finally {
            scene.close()
        }
        assertTrue(measured.width > 0 && measured.height > 0, "Formula did not lay out")
        assertTrue(bytes.isNotEmpty(), "PNG encode failed")
        return caretMap to bytes
    }

    private fun renderDisplay(node: DisplayNodeDto, locale: LocaleDto): ByteArray {
        var measured = IntSize.Zero
        val scene = ImageComposeScene(width = 900, height = 360, density = Density(2f)) {
            RustMathTheme(themeMode = ThemeMode.LIGHT) {
                Box(
                    modifier = Modifier
                        .background(Color.White)
                        .padding(16.dp)
                        .onGloballyPositioned { measured = it.size },
                ) {
                    DisplayFormulaView(node, 26.sp, Color.Black, locale = locale)
                }
            }
        }
        val bytes = try {
            val image = scene.render(nanoTime = 0L)
            image.encodeToData()?.bytes ?: ByteArray(0)
        } finally {
            scene.close()
        }
        assertTrue(measured.width > 0 && measured.height > 0, "Display formula did not lay out")
        assertTrue(bytes.isNotEmpty(), "Display PNG encode failed")
        return bytes
    }

    @Test
    fun mainRowCaretAfterExitingSupAndSubStaysOnMathAxis() {
        // `x^2 + x_1`
        val root = RowNode(
            listOf(
                varToken("x"),
                MathNode.Sup(RowNode(listOf(digitToken('2')))),
                opToken("+"),
                varToken("x"),
                MathNode.Sub(RowNode(listOf(digitToken('1')))),
            ),
        )
        val (caretMap, _) = renderEditable(root, Selection.collapsed(SlotPath(), 5))
        val atStart = assertNotNull(caretMap.anchorFor(Cursor(SlotPath(), 0)), "Missing anchor 0")
        val afterSup = assertNotNull(caretMap.anchorFor(Cursor(SlotPath(), 2)), "Missing anchor after Sup")
        val afterSub = assertNotNull(caretMap.anchorFor(Cursor(SlotPath(), 5)), "Missing anchor after Sub")
        val insideSup = assertNotNull(
            caretMap.anchorFor(Cursor(SlotPath().child(1, 0), 1)),
            "Missing anchor inside Sup",
        )
        val insideSub = assertNotNull(
            caretMap.anchorFor(Cursor(SlotPath().child(4, 0), 1)),
            "Missing anchor inside Sub",
        )

        val startH = atStart.yBottom - atStart.yTop
        val afterSupH = afterSup.yBottom - afterSup.yTop
        val afterSubH = afterSub.yBottom - afterSub.yTop

        // Main-row carets after exiting Sup/Sub must align vertically with anchor 0 (the main MathAxis).
        assertTrue(abs(afterSup.midY - atStart.midY) <= 1.5f, "Caret after Sup floated off axis: ${afterSup.midY} vs ${atStart.midY}")
        assertTrue(abs(afterSub.midY - atStart.midY) <= 1.5f, "Caret after Sub sank off axis: ${afterSub.midY} vs ${atStart.midY}")
        assertTrue(abs(afterSupH - startH) <= 1.5f, "Caret height shrunk after Sup: $afterSupH vs $startH")
        assertTrue(abs(afterSubH - startH) <= 1.5f, "Caret height shrunk after Sub: $afterSubH vs $startH")

        // Script-slot carets themselves remain raised / lowered relative to the main axis.
        assertTrue(insideSup.midY < atStart.midY - 4f, "Caret inside Sup should be raised above main axis")
        assertTrue(insideSub.midY > atStart.midY + 4f, "Caret inside Sub should be lowered below main axis")
    }

    @Test
    fun mainRowCaretAfterTallFractionStaysCenteredOnMathAxis() {
        val root = RowNode(
            listOf(
                MathNode.Fraction(
                    num = RowNode(listOf(varToken("x"), MathNode.Sup(RowNode(listOf(digitToken('2')))), opToken("-"), digitToken('1'))),
                    den = RowNode(listOf(varToken("x"), opToken("+"), digitToken('1'))),
                ),
                opToken("="),
                digitToken('3'),
            ),
        )
        val (caretMap, _) = renderEditable(root, Selection.collapsed(SlotPath(), 1))
        val beforeFrac = assertNotNull(caretMap.anchorFor(Cursor(SlotPath(), 0)))
        val afterFrac = assertNotNull(caretMap.anchorFor(Cursor(SlotPath(), 1)))
        val atEnd = assertNotNull(caretMap.anchorFor(Cursor(SlotPath(), 3)))
        assertTrue(abs(beforeFrac.midY - afterFrac.midY) <= 1.5f, "Before/after fraction caret misaligned")
        assertTrue(abs(afterFrac.midY - atEnd.midY) <= 1.5f, "After-fraction and end caret misaligned")
    }

    @Test
    fun editableGalleryOfThirtyPlusNestedFormulasRendersWithValidCaretMaps() {
        val scripts = listOf(
            "x^2 - 5x + 6 = 0",
            "-x + 3 = -2x - 7",
            "(x + 1)/(x - 1) = 2/3",
            "((1/2) + (3/4))/(5/6)",
            "sqrt(2x - 1) - sqrt(x - 4) = 2",
            "root(3, x^2 + 1) = 4",
            "|2x - 3| + |x + 1| = 5",
            "sin(x)^2 + cos(x)^2 = 1",
            "tan(pi/4) + cot(pi/3)",
            "log(2, x^2 - 1) = 3",
            "ln(e^x + 1)",
            "2^(x + 1) - 3^(x - 1) = 0",
            "x_1 + x_2 = -b/a",
            "(-b + sqrt(b^2 - 4a*c))/(2a)",
            "a^(b^c) + x_(i+1)",
            "(a/b)^2 + (c/d)^3",
            "1/(1 + 1/(1 + 1/x))",
            "sqrt(1 + sqrt(2 + sqrt(3)))",
            "5!/(2!*3!)",
            "abs(x^2 - 4) <= 5",
        )
        val extraNodes = listOf(
            RowNode(listOf(MathNode.DerivHead(null, RowNode(listOf(varToken("x")))), varToken("x"), MathNode.Sup(RowNode(listOf(digitToken('3')))))),
            RowNode(listOf(MathNode.DerivHead(RowNode(listOf(digitToken('2'))), RowNode(listOf(varToken("x")))), MathNode.FuncHead("sin"), varToken("x"))),
            RowNode(listOf(MathNode.LimitHead(RowNode(listOf(varToken("x"))), RowNode(listOf(digitToken('0'))), LimitDirection.RIGHT), MathNode.Fraction(RowNode(listOf(MathNode.FuncHead("sin"), varToken("x"))), RowNode(listOf(varToken("x")))))),
            RowNode(listOf(MathNode.SigmaHead(RowNode(listOf(varToken("k"))), RowNode(listOf(digitToken('1'))), RowNode(listOf(varToken("n")))), varToken("k"), MathNode.Sup(RowNode(listOf(digitToken('2')))))),
            RowNode(listOf(MathNode.IntegralNode(RowNode(listOf(digitToken('0'))), RowNode(listOf(digitToken('1'))), RowNode(listOf(varToken("x"), MathNode.Sup(RowNode(listOf(digitToken('2')))))), RowNode(listOf(varToken("x")))))),
            RowNode(listOf(MathNode.IntegralNode(null, null, RowNode(listOf(MathNode.Fraction(RowNode(listOf(digitToken('1'))), RowNode(listOf(varToken("x")))))), RowNode(listOf(varToken("x")))))),
            RowNode(listOf(MathNode.Binom(BinomKind.CHOOSE, RowNode(listOf(digitToken('7'))), RowNode(listOf(digitToken('3')))))),
            RowNode(listOf(MathNode.Binom(BinomKind.PERMUTATION, RowNode(listOf(varToken("n"))), RowNode(listOf(varToken("k")))))),
            RowNode(listOf(MathNode.MatrixNode(listOf(listOf(RowNode(listOf(digitToken('1'))), RowNode(listOf(digitToken('2')))), listOf(RowNode(listOf(digitToken('3'))), RowNode(listOf(digitToken('4')))))))),
            RowNode(listOf(MathNode.SystemNode(listOf(TextToAstParser.parse("2x + y = 5"), TextToAstParser.parse("x - y = 1"))))),
            RowNode(listOf(MathNode.FuncHead("log"), MathNode.Sub(RowNode(listOf(digitToken('2')))), varToken("x"))),
            RowNode(listOf(MathNode.MixedFraction(RowNode(listOf(digitToken('2'))), RowNode(listOf(digitToken('1'))), RowNode(listOf(digitToken('3')))), opToken("+"), MathNode.Fraction(RowNode(listOf(digitToken('1'))), RowNode(listOf(digitToken('6')))))),
        )
        assertTrue(scripts.size + extraNodes.size >= 31, "Gallery must cover at least 30 formulas")

        for ((idx, expr) in scripts.withIndex()) {
            val root = TextToAstParser.parse(expr)
            val locale = if (idx % 2 == 0) LocaleDto.EN else LocaleDto.RU
            val (caretMap, png) = renderEditable(root, Selection.collapsed(SlotPath(), root.size), locale)
            assertTrue(caretMap.allAnchors().isNotEmpty(), "Empty CaretMap for [$expr]")
            assertTrue(png.size > 500, "Unexpectedly tiny PNG for [$expr]")
        }
        for ((idx, root) in extraNodes.withIndex()) {
            val locale = if (idx % 2 == 0) LocaleDto.RU else LocaleDto.EN
            val (caretMap, png) = renderEditable(root, Selection.collapsed(SlotPath(), root.size), locale)
            assertTrue(caretMap.allAnchors().isNotEmpty(), "Empty CaretMap for compound #$idx")
            assertTrue(png.size > 500, "Unexpectedly tiny PNG for compound #$idx")
        }
    }

    @Test
    fun displayFormulaGalleryRendersTexConstructsInEnAndRu() {
        val x = DisplayNodeDto(DisplayNodeKindDto.Atom(AtomKindDto.SYMBOL, "x"))
        val pi = DisplayNodeDto(DisplayNodeKindDto.Atom(AtomKindDto.CONST, "pi"))
        val two = DisplayNodeDto(DisplayNodeKindDto.Atom(AtomKindDto.NUMBER, "2"))
        val one = DisplayNodeDto(DisplayNodeKindDto.Atom(AtomKindDto.NUMBER, "1"))
        val frac = DisplayNodeDto(DisplayNodeKindDto.Frac(x, two))
        val powOnFrac = DisplayNodeDto(
            DisplayNodeKindDto.Pow(
                DisplayNodeDto(DisplayNodeKindDto.Delimited(DelimKindDto.PAREN, frac)),
                two,
            ),
        )
        val cases = listOf(
            powOnFrac,
            DisplayNodeDto(DisplayNodeKindDto.Limit(x.let { "x" }, DisplayNodeDto(DisplayNodeKindDto.Atom(AtomKindDto.CONST, "inf")), LimitDirDto.RIGHT, frac)),
            DisplayNodeDto(DisplayNodeKindDto.Integral(lower = one, upper = pi, body = frac, variable = "x")),
            DisplayNodeDto(DisplayNodeKindDto.EvalBar(body = powOnFrac, variable = "x", lower = one, upper = pi)),
            DisplayNodeDto(DisplayNodeKindDto.Sigma("k", one, DisplayNodeDto(DisplayNodeKindDto.Atom(AtomKindDto.SYMBOL, "n")), DisplayNodeDto(DisplayNodeKindDto.Pow(DisplayNodeDto(DisplayNodeKindDto.Atom(AtomKindDto.SYMBOL, "k")), two)))),
            DisplayNodeDto(DisplayNodeKindDto.Matrix(MatrixDelimDto.BRACKET, augmentedCol = 1, rows = listOf(listOf(one, two), listOf(x, pi)))),
            DisplayNodeDto(DisplayNodeKindDto.Stack(StackDelimDto.BRACE, listOf(DisplayNodeDto(DisplayNodeKindDto.Rel(RelOpDto.EQ, x, one)), DisplayNodeDto(DisplayNodeKindDto.Rel(RelOpDto.LE, x, pi))))),
            DisplayNodeDto(DisplayNodeKindDto.Binom(BinomKindDto.CHOOSE, DisplayNodeDto(DisplayNodeKindDto.Atom(AtomKindDto.SYMBOL, "n")), DisplayNodeDto(DisplayNodeKindDto.Atom(AtomKindDto.SYMBOL, "k")))),
            DisplayNodeDto(DisplayNodeKindDto.IntervalSet(listOf(IntervalItemDto(EndpointDto.NegInf, EndpointDto.Finite(one, true))))),
            DisplayNodeDto(DisplayNodeKindDto.Unary(UnaryOpDto.NEG, DisplayNodeDto(DisplayNodeKindDto.Root(two, x)))),
            DisplayNodeDto(DisplayNodeKindDto.Mixed(two, one, DisplayNodeDto(DisplayNodeKindDto.Atom(AtomKindDto.NUMBER, "3")))),
        )
        for (locale in listOf(LocaleDto.EN, LocaleDto.RU)) {
            for (node in cases) {
                val png = renderDisplay(node, locale)
                assertTrue(png.size > 500, "Display render too small for $node ($locale)")
            }
        }
    }

    @Test
    fun headlessSessionTypingSupAndExitingRightProducesValidCursor() {
        val session = HeadlessEditorSession()
        session.runScript("x ^ 2 right + 1")
        val (caretMap, _) = renderEditable(session.state.root, session.state.selection)
        val active = assertNotNull(caretMap.anchorFor(Cursor(session.state.selection.focus.path, session.state.selection.focus.index)))
        val start = assertNotNull(caretMap.anchorFor(Cursor(SlotPath(), 0)))
        assertTrue(abs(active.midY - start.midY) <= 1.5f, "Active cursor after `x^2 + 1` not aligned on MathAxis")
    }
}
