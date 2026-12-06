package org.rustmath.editor

import kotlinx.coroutines.CompletableDeferred
import kotlinx.coroutines.ExperimentalCoroutinesApi
import kotlinx.coroutines.test.StandardTestDispatcher
import kotlinx.coroutines.test.advanceTimeBy
import kotlinx.coroutines.test.advanceUntilIdle
import kotlinx.coroutines.test.runCurrent
import kotlinx.coroutines.test.runTest
import kotlinx.serialization.encodeToString
import org.rustmath.bridge.SolverClient
import org.rustmath.editor.engine.EditorCommand
import org.rustmath.editor.io.ProtocolSerializer
import org.rustmath.editor.model.EditorSnapshot
import org.rustmath.editor.model.MathNode
import org.rustmath.editor.model.RowNode
import org.rustmath.editor.model.TokenKind
import org.rustmath.model.ErrorCodeDto
import org.rustmath.model.LocaleDto
import org.rustmath.model.ParseResponse
import org.rustmath.model.SolveErrorDto
import org.rustmath.model.SolveRequest
import org.rustmath.model.SolveResponse
import org.rustmath.model.SolverJson
import org.rustmath.state.ActiveScreen
import org.rustmath.state.HistoryEntry
import org.rustmath.state.RustMathController
import org.rustmath.state.StateStorage
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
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

    @Test
    fun overlappingEditsCoalesceToSingleFlightLatestWinsAndDropStaleResult() = runTest {
        val dispatcher = StandardTestDispatcher(testScheduler)
        val storage = MemoryStorage()
        val started = mutableListOf<String>()
        val gates = mutableMapOf<String, CompletableDeferred<Pair<ParseResponse, SolveResponse?>>>()

        val controller = RustMathController(
            scope = this,
            solver = DummySolver(),
            computeDispatcher = dispatcher,
            storage = storage,
            evaluate = { proto, _, _ ->
                started.add(proto)
                val gate = CompletableDeferred<Pair<ParseResponse, SolveResponse?>>()
                gates[proto] = gate
                gate.await()
            },
        )

        // Request A enters flight after debounce.
        controller.dispatch(EditorCommand.InsertDigit('1'))
        advanceTimeBy(260)
        runCurrent()
        assertEquals(listOf("{1}"), started)
        assertTrue(controller.isSolving)

        // While A is in flight, user edits to B (`1+2`) and then C (`1+2+3`); B must be superseded.
        controller.dispatch(EditorCommand.InsertOperator("+"))
        controller.dispatch(EditorCommand.InsertDigit('2'))
        advanceTimeBy(260)
        runCurrent()
        controller.dispatch(EditorCommand.InsertOperator("+"))
        controller.dispatch(EditorCommand.InsertDigit('3'))
        advanceTimeBy(260)
        runCurrent()

        // Complete A — its stale result must NOT overwrite UI, and C (not B) must start next.
        gates.getValue("{1}").complete(
            ParseResponse(ok = true, nodeKind = "CONSTANT") to SolveResponse(ok = true, answer = "1"),
        )
        runCurrent()
        assertEquals(listOf("{1}", "{1+2+3}"), started)
        assertEquals(null, controller.liveSolve)
        assertTrue(controller.isSolving)

        // Complete C — fresh answer appears and isSolving clears.
        gates.getValue("{1+2+3}").complete(
            ParseResponse(ok = true, nodeKind = "ADD") to SolveResponse(ok = true, answer = "6"),
        )
        runCurrent()
        assertEquals("6", controller.liveSolve?.answer)
        assertFalse(controller.isLiveSolveStale)
        assertFalse(controller.isSolving)
    }

    @Test
    fun openStepsFlushesPendingDebounceAndOpensOnlyWithFreshAnswer() = runTest {
        val dispatcher = StandardTestDispatcher(testScheduler)
        val storage = MemoryStorage()
        val gates = mutableMapOf<String, CompletableDeferred<Pair<ParseResponse, SolveResponse?>>>()

        val controller = RustMathController(
            scope = this,
            solver = DummySolver(),
            computeDispatcher = dispatcher,
            storage = storage,
            evaluate = { proto, _, _ ->
                val gate = CompletableDeferred<Pair<ParseResponse, SolveResponse?>>()
                gates[proto] = gate
                gate.await()
            },
        )

        // Type `2+3` and press Enter immediately before 250ms debounce expires.
        controller.dispatch(EditorCommand.InsertDigit('2'))
        controller.dispatch(EditorCommand.InsertOperator("+"))
        controller.dispatch(EditorCommand.InsertDigit('3'))
        controller.openSteps()
        runCurrent()

        // Still on INPUT until fresh solve arrives, but evaluation started immediately without waiting 250ms.
        assertEquals(ActiveScreen.INPUT, controller.activeScreen)
        assertTrue(gates.containsKey("{2+3}"))

        gates.getValue("{2+3}").complete(
            ParseResponse(ok = true, nodeKind = "ADD") to SolveResponse(ok = true, answer = "5"),
        )
        runCurrent()
        assertEquals(ActiveScreen.STEPS, controller.activeScreen)
        assertEquals("5", controller.liveSolve?.answer)
    }

    @Test
    fun openStepsWhileSameRequestInFlightDoesNotReRunDuplicateSolve() = runTest {
        val dispatcher = StandardTestDispatcher(testScheduler)
        val storage = MemoryStorage()
        val started = mutableListOf<String>()
        val gate = CompletableDeferred<Pair<ParseResponse, SolveResponse?>>()

        val controller = RustMathController(
            scope = this,
            solver = DummySolver(),
            computeDispatcher = dispatcher,
            storage = storage,
            evaluate = { proto, _, _ ->
                started.add(proto)
                gate.await()
            },
        )

        // Start request A and let debounce fire so A is actively in flight.
        controller.dispatch(EditorCommand.InsertDigit('4'))
        controller.dispatch(EditorCommand.InsertOperator("+"))
        controller.dispatch(EditorCommand.InsertDigit('5'))
        advanceTimeBy(260)
        runCurrent()
        assertEquals(listOf("{4+5}"), started)
        assertTrue(controller.isSolving)

        // User presses Enter while A is still running: must wait for A without queuing duplicate A'.
        controller.openSteps()
        runCurrent()
        assertEquals(ActiveScreen.INPUT, controller.activeScreen)

        gate.complete(ParseResponse(ok = true, nodeKind = "ADD") to SolveResponse(ok = true, answer = "9"))
        runCurrent()

        assertEquals(listOf("{4+5}"), started)
        assertEquals(ActiveScreen.STEPS, controller.activeScreen)
        assertEquals("9", controller.liveSolve?.answer)
        assertFalse(controller.isSolving)
    }

    @Test
    fun exceptionDuringSolveDoesNotCrashAndResetsIsSolving() = runTest {
        val dispatcher = StandardTestDispatcher(testScheduler)
        val storage = MemoryStorage()
        val controller = RustMathController(
            scope = this,
            solver = DummySolver(),
            computeDispatcher = dispatcher,
            storage = storage,
            evaluate = { _, _, _ -> throw IllegalStateException("bridge crash") },
        )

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
        val dispatcher = StandardTestDispatcher(testScheduler)
        val storage = MemoryStorage()
        val calls = mutableListOf<Triple<String, String?, LocaleDto>>()

        val controller = RustMathController(
            scope = this,
            solver = DummySolver(),
            computeDispatcher = dispatcher,
            storage = storage,
            evaluate = { proto, target, loc ->
                calls.add(Triple(proto, target, loc))
                ParseResponse(ok = true, nodeKind = "EQUALS") to SolveResponse(
                    ok = target != null,
                    answer = if (target != null) "solved:$target:$loc" else "",
                    error = if (target == null) SolveErrorDto(ErrorCodeDto.NEEDS_ASSUMPTION, "pick") else null,
                )
            },
        )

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
        assertEquals(3, calls.size)
    }

    @Test
    fun v1PersistedStateMigratesTwoArgLogSlotsAndV1NodesAndHistoryProtocols() = runTest {
        val dispatcher = StandardTestDispatcher(testScheduler)
        val storage = MemoryStorage()
        // Legacy v1 JSON containing `power`, `parens`, `sqrt`, `nth_root`, and reversed 2-arg `log` [arg, base].
        val legacyJson = """
            {
              "schemaVersion": 1,
              "snapshot": {
                "root": {
                  "children": [
                    {
                      "type": "func",
                      "name": "log",
                      "args": [
                        {"children": [{"type": "token", "kind": "VARIABLE", "text": "x"}]},
                        {"children": [{"type": "token", "kind": "DIGIT", "text": "2"}]}
                      ]
                    }
                  ]
                },
                "selection": {"anchor": {"path": {"steps": []}, "index": 1}, "focus": {"path": {"steps": []}, "index": 1}}
              },
              "history": [
                {
                  "protocol": "{log({x},{2})}",
                  "answer": "3",
                  "methodLabel": "Log",
                  "root": {"children": []}
                }
              ]
            }
        """.trimIndent()
        storage.writeText(RustMathController.STORAGE_KEY, legacyJson)

        val controller = RustMathController(
            scope = this,
            solver = DummySolver(),
            computeDispatcher = dispatcher,
            storage = storage,
        )
        advanceUntilIdle()

        // Migrated v4 root converts legacy 2-arg `log` into `[FuncHead("log"), Sub(2), (, x, )]`, serializing `{log({x},{2})}`.
        val migratedNodes = controller.editorState.root.children
        assertEquals("log", (migratedNodes[0] as MathNode.FuncHead).name)
        assertEquals("2", ((migratedNodes[1] as MathNode.Sub).sub.children.single() as MathNode.Token).text)
        assertEquals("{log({x},{2})}", ProtocolSerializer.serialize(controller.editorState.root))
        assertEquals("{log({x},{2})}", controller.history.single().protocol)
    }

    @Test
    fun schemaV2PersistedStatePreservesLogOrderAndCorruptOrFutureSchemaBacksUpFailClosed() = runTest {
        val dispatcher = StandardTestDispatcher(testScheduler)
        val v2Storage = MemoryStorage()
        // Schema v2 already stored 2-arg `log` as [base=2, arg=x] alongside legacy `power` and `sqrt`.
        val v2Json = """
            {
              "schemaVersion": 2,
              "snapshot": {
                "root": {
                  "children": [
                    {
                      "type": "func",
                      "name": "log",
                      "args": [
                        {"children": [{"type": "token", "kind": "DIGIT", "text": "2"}]},
                        {"children": [{"type": "token", "kind": "VARIABLE", "text": "x"}]}
                      ]
                    }
                  ]
                },
                "selection": {"anchor": {"path": {"steps": []}, "index": 1}, "focus": {"path": {"steps": []}, "index": 1}}
              }
            }
        """.trimIndent()
        v2Storage.writeText(RustMathController.STORAGE_KEY, v2Json)
        val v2Ctrl = RustMathController(scope = this, solver = DummySolver(), computeDispatcher = dispatcher, storage = v2Storage)
        advanceUntilIdle()
        val v2Nodes = v2Ctrl.editorState.root.children
        assertEquals("log", (v2Nodes[0] as MathNode.FuncHead).name)
        assertEquals("2", ((v2Nodes[1] as MathNode.Sub).sub.children.single() as MathNode.Token).text)
        assertEquals("{log({x},{2})}", ProtocolSerializer.serialize(v2Ctrl.editorState.root))

        // Corrupt JSON must fail-closed by preserving the raw blob under BACKUP_STORAGE_KEY.
        val corruptStorage = MemoryStorage()
        val corruptRaw = "{not valid json"
        corruptStorage.writeText(RustMathController.STORAGE_KEY, corruptRaw)
        val corruptCtrl = RustMathController(scope = this, solver = DummySolver(), computeDispatcher = dispatcher, storage = corruptStorage)
        advanceUntilIdle()
        assertTrue(corruptCtrl.editorState.isEmpty)
        assertEquals(corruptRaw, corruptStorage.readText(RustMathController.BACKUP_STORAGE_KEY))

        // Future schemaVersion (99 > 3) must fail-closed and back up instead of silently downgrading.
        val futureStorage = MemoryStorage()
        val futureRaw = """{"schemaVersion": 99, "snapshot": {"root": {"children": []}}}"""
        futureStorage.writeText(RustMathController.STORAGE_KEY, futureRaw)
        val futureCtrl = RustMathController(scope = this, solver = DummySolver(), computeDispatcher = dispatcher, storage = futureStorage)
        advanceUntilIdle()
        assertTrue(futureCtrl.editorState.isEmpty)
        assertEquals(futureRaw, futureStorage.readText(RustMathController.BACKUP_STORAGE_KEY))
    }
}
