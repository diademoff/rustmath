package org.rustmath.ui

import org.rustmath.ui.screens.CaseStepsColumn
import androidx.compose.foundation.background
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.padding
import androidx.compose.runtime.Composable
import androidx.compose.runtime.CompositionLocalProvider
import androidx.compose.ui.ImageComposeScene
import androidx.compose.ui.Modifier
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.layout.onGloballyPositioned
import androidx.compose.ui.unit.Density
import androidx.compose.ui.unit.IntSize
import androidx.compose.ui.unit.dp
import androidx.compose.ui.unit.sp
import kotlinx.coroutines.test.StandardTestDispatcher
import kotlinx.coroutines.test.advanceUntilIdle
import kotlinx.coroutines.test.runTest
import org.rustmath.bridge.SolverClient
import org.rustmath.editor.io.ProtocolSerializer
import org.rustmath.editor.io.TextToAstParser
import org.rustmath.export.SolutionExporter
import org.rustmath.model.ActionHintDto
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
import org.rustmath.model.ParseResponse
import org.rustmath.model.RelOpDto
import org.rustmath.model.SolveModePatchDto
import org.rustmath.model.SolveRequest
import org.rustmath.model.SolveResponse
import org.rustmath.model.StackDelimDto
import org.rustmath.model.StepCardDto
import org.rustmath.model.TextSpanDto
import org.rustmath.model.UnaryOpDto
import org.rustmath.model.VerifySummaryDto
import org.rustmath.state.ActiveScreen
import org.rustmath.state.RustMathController
import org.rustmath.state.StateStorage
import org.rustmath.ui.i18n.uiStringsFor
import org.rustmath.ui.math.DisplayFormulaView
import org.rustmath.ui.math.LocalFormulaLocale
import org.rustmath.ui.screens.FocusModeView
import org.rustmath.ui.theme.RustMathTheme
import org.rustmath.ui.theme.ThemeMode
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNull
import kotlin.test.assertTrue

/** Guards the lossless display pipeline: all 22 node kinds and every export format. */
@OptIn(kotlinx.coroutines.ExperimentalCoroutinesApi::class)
class LosslessDisplayGateTest {
    private fun atom(text: String) = DisplayNodeDto(DisplayNodeKindDto.Atom(AtomKindDto.SYMBOL, text))

    private fun num(text: String) = DisplayNodeDto(DisplayNodeKindDto.Atom(AtomKindDto.NUMBER, text))

    private fun finite(value: String, inclusive: Boolean) = EndpointDto.Finite(num(value), inclusive)

    private fun fixtureNodes(): List<Pair<String, DisplayNodeDto>> = listOf(
        "atom" to atom("x"),
        "sub" to DisplayNodeDto(DisplayNodeKindDto.Sub(atom("a"), num("2"))),
        "unary" to DisplayNodeDto(DisplayNodeKindDto.Unary(UnaryOpDto.NEG, atom("x"))),
        "plus_minus" to DisplayNodeDto(DisplayNodeKindDto.PlusMinus(num("1"), num("2"))),
        "add" to DisplayNodeDto(DisplayNodeKindDto.Add(listOf(atom("x"), num("1")))),
        "mul" to DisplayNodeDto(DisplayNodeKindDto.Mul(listOf(num("2"), atom("x")))),
        "frac" to DisplayNodeDto(DisplayNodeKindDto.Frac(num("1"), atom("x"))),
        "mixed" to DisplayNodeDto(DisplayNodeKindDto.Mixed(num("2"), num("1"), num("3"))),
        "pow" to DisplayNodeDto(DisplayNodeKindDto.Pow(atom("x"), num("2"))),
        "root" to DisplayNodeDto(DisplayNodeKindDto.Root(degree = num("3"), radicand = atom("x"))),
        "delimited" to DisplayNodeDto(DisplayNodeKindDto.Delimited(DelimKindDto.PAREN, atom("x"))),
        "func" to DisplayNodeDto(DisplayNodeKindDto.Func(name = "sin", order = 0, args = listOf(atom("x")))),
        "deriv" to DisplayNodeDto(DisplayNodeKindDto.Deriv(1, "x", atom("x"))),
        "prime" to DisplayNodeDto(DisplayNodeKindDto.Prime(1, atom("y"))),
        "limit" to DisplayNodeDto(DisplayNodeKindDto.Limit("x", num("0"), LimitDirDto.BOTH, atom("x"))),
        "integral" to DisplayNodeDto(DisplayNodeKindDto.Integral(num("0"), num("1"), atom("x"), "x")),
        "eval_bar" to DisplayNodeDto(DisplayNodeKindDto.EvalBar(atom("x"), "x", num("0"), num("1"))),
        "sigma" to DisplayNodeDto(DisplayNodeKindDto.Sigma("i", num("1"), num("n"), atom("i"))),
        "matrix" to DisplayNodeDto(
            DisplayNodeKindDto.Matrix(
                delim = MatrixDelimDto.BRACKET,
                augmentedCol = 1,
                rows = listOf(listOf(num("1"), num("2")), listOf(num("3"), num("4"))),
            ),
        ),
        "stack" to DisplayNodeDto(DisplayNodeKindDto.Stack(StackDelimDto.BRACE, listOf(atom("x"), atom("y")))),
        "interval_set" to DisplayNodeDto(DisplayNodeKindDto.IntervalSet(listOf(IntervalItemDto(finite("0", true), finite("1", false))))),
        "binom" to DisplayNodeDto(DisplayNodeKindDto.Binom(BinomKindDto.CHOOSE, num("5"), num("2"))),
        "rel" to DisplayNodeDto(DisplayNodeKindDto.Rel(RelOpDto.EQ, atom("x"), num("2"))),
    )

    private fun renderAndMeasure(locale: LocaleDto, content: @Composable () -> Unit): ByteArray {
        var measured = IntSize.Zero
        val scene = ImageComposeScene(width = 600, height = 400, density = Density(2f)) {
            RustMathTheme(themeMode = ThemeMode.LIGHT) {
                CompositionLocalProvider(LocalFormulaLocale provides locale) {
                    Column(
                        modifier = Modifier
                            .background(Color.White)
                            .padding(12.dp)
                            .onGloballyPositioned { measured = it.size },
                    ) {
                        content()
                    }
                }
            }
        }
        val bytes = try {
            val image = scene.render(nanoTime = 0L)
            assertTrue(image.width > 0 && image.height > 0, "Skia render failed")
            image.encodeToData()?.bytes ?: ByteArray(0)
        } finally {
            scene.close()
        }
        assertTrue(bytes.isNotEmpty(), "Skia PNG encode failed")
        assertTrue(measured.width > 0 && measured.height > 0, "Content did not lay out")
        return bytes
    }

    @Test
    fun everyDisplayNodeKindRendersHeadless() {
        val nodes = fixtureNodes()
        assertEquals(23, nodes.size)
        for ((_, node) in nodes) {
            for (locale in listOf(LocaleDto.EN, LocaleDto.RU)) {
                renderAndMeasure(locale) { DisplayFormulaView(node, 24.sp, Color.Black) }
            }
        }
    }

    @Test
    fun latexFormatterCoversEveryDisplayNodeKind() {
        for ((name, node) in fixtureNodes()) {
            val latex = SolutionExporter.displayNodeToLatex(node)
            assertTrue(latex.isNotBlank(), "$name produced no LaTeX")
            assertFalse(latex.contains("null"), "$name leaked a null into LaTeX")
        }
        val latex = fixtureNodes().associate { (name, node) -> name to SolutionExporter.displayNodeToLatex(node) }
        assertTrue(latex.getValue("frac").contains("\\frac"))
        assertTrue(latex.getValue("root").contains("\\sqrt"))
        assertTrue(latex.getValue("integral").contains("\\int"))
        assertTrue(latex.getValue("limit").contains("\\lim"))
        assertTrue(latex.getValue("sigma").contains("\\sum"))
        assertTrue(latex.getValue("matrix").contains("\\begin{array}"))
        assertTrue(latex.getValue("binom").contains("\\binom"))
        val plainMatrix = DisplayNodeDto(
            DisplayNodeKindDto.Matrix(MatrixDelimDto.BRACKET, null, listOf(listOf(num("1"), num("2")))),
        )
        assertTrue(SolutionExporter.displayNodeToLatex(plainMatrix).contains("\\begin{bmatrix}"))
        val notEqual = DisplayNodeDto(DisplayNodeKindDto.Rel(RelOpDto.NEQ, atom("x"), num("2")))
        assertTrue(SolutionExporter.displayNodeToLatex(notEqual).contains("\\neq"))
        assertTrue(
            SolutionExporter.spansToLatex(listOf(TextSpanDto.Text("so "), TextSpanDto.Math(atom("x")))).contains("x"),
        )
        assertEquals("e", SolutionExporter.displayNodeToLatex(DisplayNodeDto(DisplayNodeKindDto.Atom(AtomKindDto.CONST, "e"))))
        assertEquals("i", SolutionExporter.displayNodeToLatex(DisplayNodeDto(DisplayNodeKindDto.Atom(AtomKindDto.CONST, "i"))))
        assertEquals("\\pi", SolutionExporter.displayNodeToLatex(DisplayNodeDto(DisplayNodeKindDto.Atom(AtomKindDto.CONST, "pi"))))
        assertEquals("\\infty", SolutionExporter.displayNodeToLatex(DisplayNodeDto(DisplayNodeKindDto.Atom(AtomKindDto.CONST, "inf"))))
        val logBase = DisplayNodeDto(DisplayNodeKindDto.Func("log", order = 0, base = num("2"), exp = num("3"), args = listOf(atom("x"))))
        assertTrue(SolutionExporter.displayNodeToLatex(logBase).contains("_{2}^{3}"))
    }

    private fun exportResponse() = SolveResponse(
        ok = true,
        problem = "x^2 = 9",
        methodId = "factor",
        methodLabel = "Factor",
        answer = "x = 3",
        answerSpans = listOf(TextSpanDto.Math(num("3"))),
        domain = "R",
        verified = true,
        confidence = "proved",
        confidenceLabel = "Proved",
        steps = listOf(
            StepCardDto(index = 0, text = "Factor", before = "x^2", after = "(x - 3)(x + 3)"),
            StepCardDto(index = 1, kind = "conclusion", text = "So x = 3", after = "x = 3"),
        ),
        alternatives = listOf(
            org.rustmath.model.AlternativeDto(methodId = "graph", methodLabel = "Graph", answer = "x = 3"),
        ),
        verify = VerifySummaryDto(passed = true, stepCount = 2, overallConfidence = "proved"),
    )

    @Test
    fun exportersProduceDeterministicOutputForRealResponse() {
        val response = exportResponse()
        val strings = uiStringsFor(LocaleDto.EN)
        val unicode = SolutionExporter.exportUnicode(response, 0, strings)
        assertTrue(unicode.contains(response.problem))
        assertTrue(unicode.contains("1. x^2 → (x - 3)(x + 3)"))
        assertTrue(unicode.contains("2. So x = 3"))
        val markdown = SolutionExporter.exportMarkdown(response, 0, strings)
        assertTrue(markdown.contains("## Factor"))
        assertTrue(markdown.contains("$$"))
        assertTrue(markdown.contains(strings.answerLabel))
        val latex = SolutionExporter.exportLatex(response, 0, strings)
        assertTrue(latex.contains("\\section*{Factor}"))
        assertTrue(latex.contains("\\begin{enumerate}"))
        assertTrue(latex.contains("\\rightarrow"))
        assertEquals(latex, SolutionExporter.exportLatex(response, 0, strings))
        val alternative = SolutionExporter.exportMarkdown(response, 1, strings)
        assertTrue(alternative.contains("## Graph"))
    }

    @Test
    fun focusModeRendersProgressAndNavigation() {
        for (locale in listOf(LocaleDto.EN, LocaleDto.RU)) {
            val stepOne = renderAndMeasure(locale) {
                FocusModeView(currentIndex = 0, total = 3, strings = uiStringsFor(locale), onPrevious = {}, onNext = {})
            }
            val stepThree = renderAndMeasure(locale) {
                FocusModeView(currentIndex = 2, total = 3, strings = uiStringsFor(locale), onPrevious = {}, onNext = {})
            }
            assertFalse(stepOne.contentEquals(stepThree), "FocusMode progress indicator did not update visually")
        }
    }

    @Test
    fun nestedStepRowKeepsItsBeforeExpressionInBothLocales() {
        val step = StepCardDto(
            index = 0,
            text = "Factor",
            before = "x^2 - 9",
            after = "(x - 3)(x + 3)",
            beforeDisplay = DisplayNodeDto(DisplayNodeKindDto.Pow(atom("x"), num("2"))),
            afterDisplay = DisplayNodeDto(DisplayNodeKindDto.Mul(listOf(atom("x"), atom("y")))),
        )
        for (locale in listOf(LocaleDto.EN, LocaleDto.RU)) {
            val withoutBefore = renderAndMeasure(locale) {
                CaseStepsColumn(listOf(step.copy(beforeDisplay = null, before = "")), null, uiStringsFor(locale), true, {}, {})
            }
            val withBefore = renderAndMeasure(locale) {
                CaseStepsColumn(listOf(step), null, uiStringsFor(locale), true, {}, {})
            }
            assertFalse(withoutBefore.contentEquals(withBefore), "Missing before expression in nested step")
        }
        assertEquals("From:", uiStringsFor(LocaleDto.EN).fromExpressionLabel)
        assertEquals("Из:", uiStringsFor(LocaleDto.RU).fromExpressionLabel)
    }

    private class MemoryStorage : StateStorage {
        private val data = mutableMapOf<String, String>()
        override fun readText(key: String): String? = data[key]
        override fun writeText(key: String, value: String) {
            data[key] = value
        }
    }

    private class DummySolver : SolverClient {
        override fun version(): String = "test"
        override fun parse(protocolInput: String): ParseResponse = ParseResponse(ok = true)
        override fun solve(request: SolveRequest): SolveResponse = SolveResponse(ok = true, answer = "x")
    }

    @Test
    fun openInEditorLoadsAstResetsModesAndReturnsToInput() = runTest {
        val controller = RustMathController(
            scope = this,
            solver = DummySolver(),
            computeDispatcher = StandardTestDispatcher(testScheduler),
            storage = MemoryStorage(),
        )
        controller.applyActionHint(
            ActionHintDto(
                id = "hint",
                label = "hint",
                patch = SolveModePatchDto(allowComplex = true, analysisMode = "conic", areaMode = true),
            ),
        )
        advanceUntilIdle()
        assertTrue(controller.allowComplex)

        controller.openInEditor("{x^2-5x+6=0}")
        advanceUntilIdle()

        assertFalse(controller.allowComplex)
        assertNull(controller.analysisMode)
        assertFalse(controller.areaMode)
        assertEquals(ActiveScreen.INPUT, controller.activeScreen)
        val expected = ProtocolSerializer.serialize(TextToAstParser.parse("{x^2-5x+6=0}"))
        assertEquals(expected, ProtocolSerializer.serialize(controller.editorState.root))
    }
}
