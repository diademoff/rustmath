package org.rustmath.ui

import androidx.compose.foundation.background
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.padding
import androidx.compose.runtime.snapshots.Snapshot
import androidx.compose.ui.ImageComposeScene
import androidx.compose.ui.Modifier
import androidx.compose.ui.geometry.Offset
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.input.pointer.PointerEventType
import androidx.compose.ui.layout.onGloballyPositioned
import androidx.compose.ui.unit.Density
import androidx.compose.ui.unit.dp
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue
import org.rustmath.model.ActionHintDto
import org.rustmath.model.ErrorCodeDto
import org.rustmath.model.LocaleDto
import org.rustmath.model.PropertyRowDto
import org.rustmath.model.PropertySectionDto
import org.rustmath.model.SolveErrorDto
import org.rustmath.model.SolveModePatchDto
import org.rustmath.model.SolveResponse
import org.rustmath.model.TextSpanDto
import org.rustmath.model.VerifySummaryDto
import org.rustmath.ui.i18n.uiStringsFor
import org.rustmath.ui.screens.LiveResultCard
import org.rustmath.ui.screens.StructuredSectionsView
import org.rustmath.ui.theme.RustMathTheme
import org.rustmath.ui.theme.ThemeMode

/** Headless Compose/Skia coverage for the server-driven action picker and accordion. */
class ActionPickerRenderTest {
    private val functionHint = ActionHintDto(
        id = "function",
        label = "Analyze function",
        patch = SolveModePatchDto(analysisMode = "function", clearTargetVar = true),
    )

    private fun okResponse() = SolveResponse(
        ok = true,
        problem = "y = x^2 - 4",
        methodId = "function_analyze",
        methodLabel = "Function analysis",
        answer = "x = -2, x = 2",
        answerSpans = listOf(TextSpanDto.Text("x = -2, x = 2")),
        verify = VerifySummaryDto(
            passed = true,
            stepCount = 1,
            overallConfidence = "proved",
            confidenceLabel = "Proved",
        ),
        availableActions = listOf(functionHint),
    )

    private fun needsAssumptionResponse() = SolveResponse(
        ok = false,
        problem = "y = x^2 - 4",
        error = SolveErrorDto(
            code = ErrorCodeDto.NEEDS_ASSUMPTION,
            message = "Choose a variable to solve for",
            detail = "ambiguous_target_var: x, y",
        ),
        availableActions = listOf(functionHint),
    )

    private fun clickAfterRender(
        scene: ImageComposeScene,
        x: Float,
        y: Float,
    ) {
        scene.render()
        scene.sendPointerEvent(PointerEventType.Press, position = Offset(x, y), timeMillis = 100L)
        scene.sendPointerEvent(PointerEventType.Release, position = Offset(x, y), timeMillis = 120L)
        scene.render()
    }

    private fun assertChipApplies(response: SolveResponse) {
        var applied: ActionHintDto? = null
        var cardHeight = 0
        val scene = ImageComposeScene(width = 480, height = 320, density = Density(1f)) {
            RustMathTheme(themeMode = ThemeMode.LIGHT) {
                Box(Modifier.background(Color.White).padding(16.dp)) {
                    LiveResultCard(
                        response = response,
                        selectedTargetVar = null,
                        isStale = false,
                        strings = uiStringsFor(LocaleDto.EN),
                        onSelectTargetVar = {},
                        onApplyActionHint = { applied = it },
                        modifier = Modifier.onGloballyPositioned { cardHeight = it.size.height },
                    )
                }
            }
        }
        try {
            scene.render()
            clickAfterRender(scene, x = 40f, y = cardHeight - 30f)
            assertEquals("function", applied?.id)
        } finally {
            scene.close()
        }
    }

    @Test
    fun actionChipRendersAndAppliesOnOkResponse() {
        assertChipApplies(okResponse())
    }

    @Test
    fun actionChipRendersAndAppliesOnNeedsAssumptionResponse() {
        assertChipApplies(needsAssumptionResponse())
    }

    @Test
    fun activeChipRendersAndEmitsClearOnVerificationFailureResponse() {
        val activeClearHint = ActionHintDto(
            id = "function",
            label = "Analyze function",
            active = true,
            patch = SolveModePatchDto(clearAnalysisMode = true),
        )
        val failedResponse = SolveResponse(
            ok = false,
            problem = "|x|",
            error = SolveErrorDto(
                code = ErrorCodeDto.VERIFICATION_FAILED,
                message = "The result could not be verified",
            ),
            availableActions = listOf(activeClearHint),
        )
        assertChipApplies(failedResponse)
    }

    private fun sections() = listOf(
        PropertySectionDto(
            id = "properties",
            title = "Properties",
            rows = listOf(PropertyRowDto("Degree", listOf(TextSpanDto.Text("2")))),
        ),
        PropertySectionDto(
            id = "roots",
            title = "Roots",
            rows = listOf(PropertyRowDto("Real roots", listOf(TextSpanDto.Text("x = -2, x = 2")))),
        ),
    )

    @Test
    fun structuredSectionsAccordionTogglesOnHeaderClick() {
        var height = 0
        val scene = ImageComposeScene(width = 480, height = 400, density = Density(1f)) {
            RustMathTheme(themeMode = ThemeMode.LIGHT) {
                Box(Modifier.background(Color.White).padding(16.dp)) {
                    StructuredSectionsView(
                        sections = sections(),
                        modifier = Modifier.onGloballyPositioned { height = it.size.height },
                    )
                }
            }
        }
        try {
            var frame = 0L
            fun advance() {
                Snapshot.sendApplyNotifications()
                scene.render(++frame * 16_000_000L)
            }
            fun toggle(): Int {
                val position = Offset(52f, 40f)
                scene.sendPointerEvent(PointerEventType.Press, position, timeMillis = frame * 16)
                scene.sendPointerEvent(PointerEventType.Release, position, timeMillis = frame * 16 + 12)
                advance()
                repeat(6) { advance() }
                val movingHeight = height
                repeat(45) { advance() }
                return movingHeight
            }

            advance()
            val expandedHeight = height
            assertTrue(expandedHeight > 0)

            val closing = toggle()
            val collapsedHeight = height
            assertTrue(closing in (collapsedHeight + 1) until expandedHeight, "collapse must animate")
            assertTrue(collapsedHeight < expandedHeight, "collapsing hides the first section rows")

            assertTrue(toggle() in (collapsedHeight + 1) until expandedHeight, "expand must animate")
            assertEquals(expandedHeight, height, "expanding restores the first section rows")
        } finally {
            scene.close()
        }
    }

    @Test
    fun structuredSectionsExpandAllShowsEverySection() {
        var defaultHeight = 0
        var allHeight = 0
        val defaultScene = ImageComposeScene(width = 480, height = 400, density = Density(1f)) {
            RustMathTheme(themeMode = ThemeMode.LIGHT) {
                Box(Modifier.background(Color.White).padding(16.dp)) {
                    StructuredSectionsView(sections(), modifier = Modifier.onGloballyPositioned { defaultHeight = it.size.height })
                }
            }
        }
        val allScene = ImageComposeScene(width = 480, height = 400, density = Density(1f)) {
            RustMathTheme(themeMode = ThemeMode.LIGHT) {
                Box(Modifier.background(Color.White).padding(16.dp)) {
                    StructuredSectionsView(sections(), expandAll = true, modifier = Modifier.onGloballyPositioned { allHeight = it.size.height })
                }
            }
        }
        try {
            defaultScene.render()
            allScene.render()
            assertTrue(allHeight > defaultHeight, "expand all opens the remaining sections")
        } finally {
            defaultScene.close()
            allScene.close()
        }
    }
}
