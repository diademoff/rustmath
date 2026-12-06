package org.rustmath.editor

import androidx.compose.foundation.background
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.padding
import androidx.compose.material3.MaterialTheme
import androidx.compose.runtime.CompositionLocalProvider
import androidx.compose.ui.ImageComposeScene
import androidx.compose.ui.Modifier
import androidx.compose.ui.geometry.Offset
import androidx.compose.ui.geometry.Rect
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.unit.Density
import androidx.compose.ui.unit.dp
import androidx.compose.ui.unit.sp
import org.rustmath.editor.analysis.OdeScopeResolver
import org.rustmath.editor.analysis.RowAnalyzer
import org.rustmath.editor.engine.EditorCommand
import org.rustmath.editor.headless.HeadlessEditorSession
import org.rustmath.editor.model.Cursor
import org.rustmath.editor.model.MathNode
import org.rustmath.editor.model.SlotPath
import org.rustmath.editor.model.TokenKind
import org.rustmath.model.LocaleDto
import org.rustmath.ui.math.CaretMap
import org.rustmath.ui.math.LocalFormulaLocale
import org.rustmath.ui.math.MathFormulaView
import org.rustmath.ui.theme.RustMathTheme
import org.rustmath.ui.theme.ThemeMode
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

/**
 * Real Compose + Skia verification of Phase 4 UI features:
 * RU vs EN mathematical display notation via [LocalFormulaLocale], forbidden dead-zone anchor exclusion
 * in [CaretMap], read-only mirrored denominator order on `d^n/dx^n`, and scope-based italic vs upright `i`.
 */
class RealComposePhase4NotationTest {
    private fun renderWithLocalLocale(
        session: HeadlessEditorSession,
        locale: LocaleDto,
        caretMap: CaretMap = CaretMap(),
    ): Map<String, Rect> {
        val bounds = linkedMapOf<String, Rect>()
        val scene = ImageComposeScene(width = 900, height = 280, density = Density(2f)) {
            RustMathTheme(themeMode = ThemeMode.LIGHT) {
                CompositionLocalProvider(LocalFormulaLocale provides locale) {
                    Box(Modifier.background(Color.White).padding(24.dp)) {
                        MathFormulaView(
                            root = session.state.root,
                            baseFontSize = 28.sp,
                            textColor = MaterialTheme.colorScheme.onSurface,
                            editable = true,
                            selection = session.state.selection,
                            highlightEmptySlots = true,
                            caretMap = caretMap,
                            onInspectBounds = { tag, rect -> bounds[tag] = rect },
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
        return bounds
    }

    @Test
    fun ruAndEnDisplayNotationPropagatesViaLocalFormulaLocaleWithoutChangingWireProtocol() {
        val s = HeadlessEditorSession().apply {
            runScript("tan x -> + cot x -> + asin x -> + log10 x -> + a div b")
        }
        val expectedProto = "{tan({x})+cot({x})+asin({x})+log10({x})+a/b}"
        assertEquals(expectedProto, s.toProtocol())

        val ruBounds = renderWithLocalLocale(s, LocaleDto.RU)
        assertTrue(ruBounds.keys.any { it.endsWith(":tg") }, "RU must render 'tg': ${ruBounds.keys}")
        assertTrue(ruBounds.keys.any { it.endsWith(":ctg") }, "RU must render 'ctg': ${ruBounds.keys}")
        assertTrue(ruBounds.keys.any { it.endsWith(":arcsin") }, "RU must render 'arcsin': ${ruBounds.keys}")
        assertTrue(ruBounds.keys.any { it.endsWith(":lg") }, "RU must render 'lg': ${ruBounds.keys}")
        assertTrue(ruBounds.keys.any { it.endsWith("::") }, "RU must render ':' for division: ${ruBounds.keys}")

        val enBounds = renderWithLocalLocale(s, LocaleDto.EN)
        assertTrue(enBounds.keys.any { it.endsWith(":tan") }, "EN must render 'tan': ${enBounds.keys}")
        assertTrue(enBounds.keys.any { it.endsWith(":cot") }, "EN must render 'cot': ${enBounds.keys}")
        assertTrue(enBounds.keys.any { it.endsWith(":sin") }, "EN must render 'sin⁻¹' base 'sin': ${enBounds.keys}")
        assertTrue(enBounds.keys.any { it.endsWith(":log") }, "EN must render 'log₁₀' base 'log': ${enBounds.keys}")
        assertTrue(enBounds.keys.any { it.endsWith(":÷") }, "EN must render '÷' for division: ${enBounds.keys}")

        // Canonical protocol is strictly locale-independent.
        assertEquals(expectedProto, s.toProtocol())
    }

    @Test
    fun prefixHeadsExcludeForbiddenAnchorsFromCaretMapAndDerivMirrorsOrderReadOnly() {
        val logSession = HeadlessEditorSession().apply { runScript("log 2 -> x ->") }
        val logMap = CaretMap()
        renderWithLocalLocale(logSession, LocaleDto.RU, logMap)
        val forbidden = RowAnalyzer.analyze(logSession.state.root).forbiddenCaretIndices
        assertEquals(setOf(1, 2), forbidden)
        val rootIndices = logMap.allAnchors().filter { it.path.isRoot }.map { it.index }.toSet()
        assertFalse(1 in rootIndices, "Forbidden anchor 1 (`log|_2`) leaked into CaretMap")
        assertFalse(2 in rootIndices, "Forbidden anchor 2 (`log_2|(`) leaked into CaretMap")
        for (anchor in logMap.allAnchors()) {
            assertEquals(Cursor(anchor.path, anchor.index), logMap.hitTest(Offset(anchor.x, anchor.midY)))
        }

        // `d^2/dx^2(x^3)` renders mirrored denominator `2` read-only without duplicating CaretMap slots!
        val derivSession = HeadlessEditorSession().apply { runScript("nderiv x cube") }
        val derivMap = CaretMap()
        val derivBounds = renderWithLocalLocale(derivSession, LocaleDto.RU, derivMap)
        assertNotNull(derivBounds["frac:root#0_d"])
        val orderAnchors = derivMap.allAnchors().filter { it.path == SlotPath().child(0, 0) }
        assertEquals(listOf(0, 1), orderAnchors.map { it.index }.sorted(), "Mirrored order must not duplicate CaretMap anchors")
        for (anchor in derivMap.allAnchors()) {
            assertEquals(Cursor(anchor.path, anchor.index), derivMap.hitTest(Offset(anchor.x, anchor.midY)))
        }
    }

    @Test
    fun boundImaginaryVariableInSigmaPropagatesScopeAndRendersCleanly() {
        val boundSigma = HeadlessEditorSession().apply {
            runScript("sigma 4")
            dispatch(EditorCommand.TapSlot(SlotPath().child(0, 0), 1))
            runScript("bs i")
            dispatch(EditorCommand.TapSlot(SlotPath(), 2))
            runScript("i -> + i")
        }
        val sigmaMap = CaretMap()
        val sigmaBounds = renderWithLocalLocale(boundSigma, LocaleDto.RU, sigmaMap)
        assertNotNull(sigmaBounds["sigma:root#0"])
        assertNotNull(sigmaBounds["tok:root#2:i"])
        assertNotNull(sigmaBounds["tok:root#5:i"])

        // Verify exact bound-variable scope propagation from RowAnalyzer & OdeScopeResolver:
        // child #2 (`i` inside Σ body) is bound -> italic variable; child #5 (`+ i` outside) -> upright constant.
        val analysis = RowAnalyzer.analyze(boundSigma.state.root)
        assertEquals(setOf("i"), analysis.boundVarsAtChild[2])
        assertTrue(analysis.boundVarsAtChild[5].isNullOrEmpty())
        val tokI = MathNode.Token(TokenKind.CONSTANT, "i")
        assertTrue(OdeScopeResolver.isBoundOrFreeVariable(tokI, setOf("i"), inBoundVarSlot = false))
        assertFalse(OdeScopeResolver.isBoundOrFreeVariable(tokI, emptySet(), inBoundVarSlot = false))
        assertTrue(OdeScopeResolver.isBoundOrFreeVariable(tokI, emptySet(), inBoundVarSlot = true))
        assertEquals("{sigma_def({i},{1},{4},{i})+\\i}", boundSigma.toProtocol())

        for (anchor in sigmaMap.allAnchors()) {
            assertEquals(Cursor(anchor.path, anchor.index), sigmaMap.hitTest(Offset(anchor.x, anchor.midY)))
        }
    }
}
