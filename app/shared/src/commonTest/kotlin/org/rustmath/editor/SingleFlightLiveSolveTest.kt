package org.rustmath.editor

import kotlinx.coroutines.CompletableDeferred
import kotlinx.coroutines.ExperimentalCoroutinesApi
import kotlinx.coroutines.test.StandardTestDispatcher
import kotlinx.coroutines.test.TestScope
import kotlinx.coroutines.test.advanceTimeBy
import kotlinx.coroutines.test.advanceUntilIdle
import kotlinx.coroutines.test.runCurrent
import kotlinx.coroutines.test.runTest
import org.rustmath.bridge.SolverClient
import org.rustmath.editor.engine.EditorCommand
import org.rustmath.model.ActionHintDto
import org.rustmath.model.ErrorCodeDto
import org.rustmath.model.LocaleDto
import org.rustmath.model.ParseResponse
import org.rustmath.model.SolveErrorDto
import org.rustmath.model.SolveModePatchDto
import org.rustmath.model.SolveRequest
import org.rustmath.model.SolveResponse
import org.rustmath.state.ActiveScreen
import org.rustmath.state.RustMathController
import org.rustmath.state.StateStorage
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

@OptIn(ExperimentalCoroutinesApi::class)
class SingleFlightLiveSolveTest {
    private class MemoryStorage : StateStorage {
        val data = mutableMapOf<String, String>()
        override fun readText(key: String): String? = data[key]
        override fun writeText(key: String, value: String) {
            data[key] = value
        }
    }

    private class DummySolver : SolverClient {
        override fun version(): String = "test"
        override fun parse(protocolInput: String): ParseResponse = ParseResponse(ok = true, nodeKind = "ADD")
        override fun solve(request: SolveRequest): SolveResponse =
            SolveResponse(ok = true, answer = "ans:${request.protocolInput}")
    }

    private fun TestScope.controllerWith(
        evaluate: suspend (SolveRequest) -> Pair<ParseResponse, SolveResponse?>,
    ) = RustMathController(
        scope = this,
        solver = DummySolver(),
        computeDispatcher = StandardTestDispatcher(testScheduler),
        storage = MemoryStorage(),
        evaluate = evaluate,
    )

    private fun parseOk() = ParseResponse(ok = true, nodeKind = "ADD")

    private fun solvedFull(answer: String) = SolveResponse(ok = true, answer = answer)

    private fun solvedPreview(answer: String) = SolveResponse(ok = true, answer = answer, isPreview = true)

    private fun hint(patch: SolveModePatchDto) = ActionHintDto(id = "hint", label = "Hint", patch = patch)

    private fun modeEcho(request: SolveRequest) = parseOk() to SolveResponse(
        ok = true,
        answer = "${request.locale}:${if (request.previewOnly) "p" else "f"}",
        isPreview = request.previewOnly,
    )

    @Test
    fun overlappingEditsCoalesceToSingleFlightLatestWinsAndDropStaleResult() = runTest {
        val started = mutableListOf<String>()
        val gates = mutableMapOf<String, CompletableDeferred<Pair<ParseResponse, SolveResponse?>>>()
        val controller = controllerWith { request ->
            started.add(request.protocolInput)
            CompletableDeferred<Pair<ParseResponse, SolveResponse?>>()
                .also { gates[request.protocolInput] = it }
                .await()
        }

        controller.dispatch(EditorCommand.InsertDigit('1'))
        advanceTimeBy(260)
        runCurrent()
        assertTrue(controller.isSolving)

        // B is superseded while A is in flight.
        controller.dispatch(EditorCommand.InsertOperator("+"))
        controller.dispatch(EditorCommand.InsertDigit('2'))
        advanceTimeBy(260)
        runCurrent()
        controller.dispatch(EditorCommand.InsertOperator("+"))
        controller.dispatch(EditorCommand.InsertDigit('3'))
        advanceTimeBy(260)
        runCurrent()

        gates.getValue("{1}").complete(parseOk() to solvedFull("1"))
        runCurrent()
        assertEquals(listOf("{1}", "{1+2+3}"), started)
        assertNull(controller.liveSolve)
        assertTrue(controller.isSolving)

        gates.getValue("{1+2+3}").complete(parseOk() to solvedFull("6"))
        runCurrent()
        assertEquals("6", controller.liveSolve?.answer)
        assertFalse(controller.isLiveSolveStale)
        assertFalse(controller.isSolving)
    }

    @Test
    fun openStepsFlushesPendingDebounceAndOpensOnlyWithFreshAnswer() = runTest {
        val requests = mutableListOf<SolveRequest>()
        val gate = CompletableDeferred<Pair<ParseResponse, SolveResponse?>>()
        val controller = controllerWith { request ->
            requests.add(request)
            gate.await()
        }

        controller.dispatch(EditorCommand.InsertDigit('2'))
        controller.dispatch(EditorCommand.InsertOperator("+"))
        controller.dispatch(EditorCommand.InsertDigit('3'))
        controller.openSteps()
        runCurrent()

        assertEquals(ActiveScreen.INPUT, controller.activeScreen)
        assertEquals(1, requests.size)
        assertFalse(requests.single().previewOnly)
        assertTrue(controller.isOpeningSteps)

        gate.complete(parseOk() to solvedFull("5"))
        runCurrent()
        assertEquals(ActiveScreen.STEPS, controller.activeScreen)
        assertEquals("5", controller.liveSolve?.answer)
        assertFalse(controller.isOpeningSteps)
    }

    @Test
    fun openStepsWhilePreviewInFlightUpgradesToFullSolve() = runTest {
        val started = mutableListOf<SolveRequest>()
        val gates = mutableMapOf<Boolean, CompletableDeferred<Pair<ParseResponse, SolveResponse?>>>()
        val controller = controllerWith { request ->
            started.add(request)
            CompletableDeferred<Pair<ParseResponse, SolveResponse?>>()
                .also { gates[request.previewOnly] = it }
                .await()
        }

        controller.dispatch(EditorCommand.InsertDigit('4'))
        controller.dispatch(EditorCommand.InsertOperator("+"))
        controller.dispatch(EditorCommand.InsertDigit('5'))
        advanceTimeBy(260)
        runCurrent()
        assertEquals(1, started.size)
        assertTrue(started.single().previewOnly)

        // Enter while the preview runs queues the full upgrade behind it.
        controller.openSteps()
        runCurrent()
        assertTrue(controller.isOpeningSteps)
        assertEquals(1, started.size)

        gates.getValue(true).complete(parseOk() to solvedPreview("9"))
        runCurrent()
        assertEquals(2, started.size)
        assertFalse(started.last().previewOnly)
        assertEquals(ActiveScreen.INPUT, controller.activeScreen)
        assertTrue(controller.isOpeningSteps)
        assertTrue(controller.liveSolve?.isPreview == true)

        gates.getValue(false).complete(parseOk() to solvedFull("9"))
        runCurrent()
        assertEquals(ActiveScreen.STEPS, controller.activeScreen)
        assertFalse(controller.isOpeningSteps)
        assertEquals("9", controller.liveSolve?.answer)
    }

    @Test
    fun identicalFullRequestInFlightDoesNotRunDuplicateSolve() = runTest {
        val started = mutableListOf<SolveRequest>()
        val gate = CompletableDeferred<Pair<ParseResponse, SolveResponse?>>()
        val controller = controllerWith { request ->
            started.add(request)
            gate.await()
        }

        controller.dispatch(EditorCommand.InsertDigit('6'))
        controller.openSteps()
        runCurrent()
        assertEquals(1, started.size)
        assertFalse(started.single().previewOnly)

        controller.openSteps()
        runCurrent()
        assertEquals(1, started.size)

        gate.complete(parseOk() to solvedFull("6"))
        runCurrent()
        assertEquals(ActiveScreen.STEPS, controller.activeScreen)
    }

    @Test
    fun exceptionDuringSolveDoesNotCrashAndResetsIsSolving() = runTest {
        val controller = controllerWith { throw IllegalStateException("bridge crash") }

        controller.dispatch(EditorCommand.InsertDigit('7'))
        advanceUntilIdle()

        assertFalse(controller.isSolving)
        assertFalse(controller.isLiveSolveStale)
        assertNotNull(controller.liveSolve)
        assertFalse(controller.liveSolve!!.ok)
        assertEquals(ErrorCodeDto.INTERNAL_RENDER_ERROR, controller.liveSolve?.error?.code)
    }

    @Test
    fun targetVariableAndLocaleUpdatesTriggerFreshEvaluations() = runTest {
        val requests = mutableListOf<SolveRequest>()
        val controller = controllerWith { request ->
            requests.add(request)
            parseOk() to SolveResponse(
                ok = request.targetVar != null,
                answer = "solved:${request.targetVar}:${request.locale}",
                error = if (request.targetVar == null) {
                    SolveErrorDto(ErrorCodeDto.NEEDS_ASSUMPTION, "pick")
                } else {
                    null
                },
            )
        }

        controller.dispatch(EditorCommand.InsertVariable("x"))
        controller.dispatch(EditorCommand.InsertRelation("="))
        controller.dispatch(EditorCommand.InsertVariable("a"))
        advanceUntilIdle()

        controller.selectTargetVariable("x")
        advanceUntilIdle()
        assertEquals("solved:x:RU", controller.liveSolve?.answer)

        controller.updateLocale(LocaleDto.EN)
        advanceUntilIdle()
        assertEquals("solved:x:EN", controller.liveSolve?.answer)
        assertEquals(3, requests.size)
    }

    @Test
    fun cachedFullSolutionReopensStepsInstantlyAndLocalePreviewStillUpdates() = runTest {
        val requests = mutableListOf<SolveRequest>()
        val controller = controllerWith { request ->
            requests.add(request)
            modeEcho(request)
        }

        controller.dispatch(EditorCommand.InsertDigit('8'))
        advanceUntilIdle()
        controller.openSteps()
        advanceUntilIdle()
        assertEquals(ActiveScreen.STEPS, controller.activeScreen)
        assertEquals("RU:f", controller.liveSolve?.answer)
        controller.closeSteps()

        // A full answer is on screen; a later locale preview may still replace it.
        controller.updateLocale(LocaleDto.EN)
        advanceUntilIdle()
        assertEquals("EN:p", controller.liveSolve?.answer)
        assertTrue(controller.liveSolve?.isPreview == true)
        assertFalse(controller.isLiveSolveStale)

        controller.updateLocale(LocaleDto.RU)
        advanceUntilIdle()
        val callsBeforeReopen = requests.size
        controller.openSteps()
        advanceUntilIdle()
        assertEquals(ActiveScreen.STEPS, controller.activeScreen)
        assertEquals("RU:f", controller.liveSolve?.answer)
        assertEquals(callsBeforeReopen, requests.size)
    }

    @Test
    fun applyActionHintPatchesModesAndClearsTargetVariable() = runTest {
        val requests = mutableListOf<SolveRequest>()
        val controller = controllerWith { request ->
            requests.add(request)
            parseOk() to solvedFull("ok")
        }

        controller.dispatch(EditorCommand.InsertDigit('2'))
        advanceUntilIdle()
        controller.selectTargetVariable("x")
        advanceUntilIdle()
        assertEquals("x", controller.selectedTargetVar)

        controller.applyActionHint(
            hint(SolveModePatchDto(allowComplex = true, analysisMode = "real", clearTargetVar = true)),
        )
        advanceUntilIdle()

        assertTrue(controller.allowComplex)
        assertEquals("real", controller.analysisMode)
        assertNull(controller.selectedTargetVar)
        val last = requests.last()
        assertTrue(last.allowComplex)
        assertEquals("real", last.analysisMode)
        assertNull(last.targetVar)
        assertTrue(last.previewOnly)
    }

    @Test
    fun applyActionHintCanClearFailedAnalysisModeAndMethod() = runTest {
        val requests = mutableListOf<SolveRequest>()
        val controller = controllerWith { request ->
            requests.add(request)
            if (request.analysisMode == "function") {
                parseOk() to SolveResponse(
                    ok = false,
                    error = org.rustmath.model.SolveErrorDto(
                        code = org.rustmath.model.ErrorCodeDto.VERIFICATION_FAILED,
                        message = "Verification failed",
                    ),
                    availableActions = listOf(
                        ActionHintDto(
                            id = "function",
                            label = "Analyze function",
                            active = true,
                            patch = SolveModePatchDto(clearAnalysisMode = true),
                        ),
                    ),
                )
            } else {
                parseOk() to solvedFull("default_ok")
            }
        }

        controller.dispatch(EditorCommand.InsertVariable("x"))
        advanceUntilIdle()
        assertEquals("default_ok", controller.liveSolve?.answer)

        controller.applyActionHint(
            ActionHintDto(
                id = "function",
                label = "Analyze function",
                active = false,
                patch = SolveModePatchDto(analysisMode = "function", clearTargetVar = true),
            ),
        )
        advanceUntilIdle()
        assertEquals("function", controller.analysisMode)
        assertFalse(controller.liveSolve?.ok == true)
        val activeHint = controller.liveSolve?.availableActions?.firstOrNull { it.id == "function" }
        assertTrue(activeHint != null && activeHint.active)

        controller.applyActionHint(activeHint)
        advanceUntilIdle()
        assertNull(controller.analysisMode)
        assertTrue(controller.liveSolve?.ok == true)
        assertEquals("default_ok", controller.liveSolve?.answer)
        assertNull(requests.last().analysisMode)
    }

    @Test
    fun rootEditResetsSolverModesAndOpeningFlag() = runTest {
        val controller = controllerWith { parseOk() to solvedFull("ok") }

        controller.dispatch(EditorCommand.InsertDigit('2'))
        advanceUntilIdle()
        controller.applyActionHint(hint(SolveModePatchDto(allowComplex = true, analysisMode = "real")))
        advanceUntilIdle()
        assertTrue(controller.allowComplex)

        controller.dispatch(EditorCommand.InsertDigit('3'))
        advanceUntilIdle()

        assertFalse(controller.allowComplex)
        assertNull(controller.analysisMode)
        assertNull(controller.selectedTargetVar)
        assertFalse(controller.isOpeningSteps)
    }
}
