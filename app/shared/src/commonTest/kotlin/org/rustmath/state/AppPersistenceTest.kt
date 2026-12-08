package org.rustmath.state

import kotlinx.coroutines.ExperimentalCoroutinesApi
import kotlinx.coroutines.test.StandardTestDispatcher
import kotlinx.coroutines.test.advanceUntilIdle
import kotlinx.coroutines.test.runTest
import org.rustmath.bridge.SolverClient
import org.rustmath.editor.io.ProtocolSerializer
import org.rustmath.editor.model.MathNode
import org.rustmath.model.LocaleDto
import org.rustmath.model.ParseResponse
import org.rustmath.model.SolveRequest
import org.rustmath.model.SolveResponse
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

@OptIn(ExperimentalCoroutinesApi::class)
class AppPersistenceTest {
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

        // Migrated root converts legacy 2-arg `log` into `[FuncHead("log"), Sub(2), (, x, )]`, serializing `{log({x},{2})}`.
        val migratedNodes = controller.editorState.root.children
        assertEquals("log", (migratedNodes[0] as MathNode.FuncHead).name)
        assertEquals("2", ((migratedNodes[1] as MathNode.Sub).sub.children.single() as MathNode.Token).text)
        assertEquals("{log({x},{2})}", ProtocolSerializer.serialize(controller.editorState.root))
        assertEquals("{log({x},{2})}", controller.history.single().protocol)
    }

    @Test
    fun schemaV2PersistedStatePreservesLogOrder() = runTest {
        val dispatcher = StandardTestDispatcher(testScheduler)
        val storage = MemoryStorage()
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
        storage.writeText(RustMathController.STORAGE_KEY, v2Json)
        val controller = RustMathController(scope = this, solver = DummySolver(), computeDispatcher = dispatcher, storage = storage)
        advanceUntilIdle()
        val nodes = controller.editorState.root.children
        assertEquals("log", (nodes[0] as MathNode.FuncHead).name)
        assertEquals("2", ((nodes[1] as MathNode.Sub).sub.children.single() as MathNode.Token).text)
        assertEquals("{log({x},{2})}", ProtocolSerializer.serialize(controller.editorState.root))
    }

    @Test
    fun corruptStateBacksUpFailClosed() = runTest {
        val dispatcher = StandardTestDispatcher(testScheduler)
        val storage = MemoryStorage()
        val corruptRaw = "{not valid json"
        storage.writeText(RustMathController.STORAGE_KEY, corruptRaw)
        val controller = RustMathController(scope = this, solver = DummySolver(), computeDispatcher = dispatcher, storage = storage)
        advanceUntilIdle()
        assertTrue(controller.editorState.isEmpty)
        assertEquals(corruptRaw, storage.readText(RustMathController.BACKUP_STORAGE_KEY))
    }

    @Test
    fun schemaV4MigratesToV5WithExpandAllDefaultFalse() {
        val v4 = """{"schemaVersion":4,"locale":"en","useDynamicColor":true}"""
        val migrated = AppStateCodec.decode(v4) as AppStateDecodeResult.Ok
        assertEquals(CURRENT_SCHEMA_VERSION, migrated.state.schemaVersion)
        assertFalse(migrated.state.expandAllSubstepsByDefault)
        assertTrue(migrated.state.useDynamicColor)
        assertEquals(LocaleDto.EN, migrated.state.locale)

        val v5 = """{"schemaVersion":5,"expandAllSubstepsByDefault":true}"""
        val current = AppStateCodec.decode(v5) as AppStateDecodeResult.Ok
        assertEquals(CURRENT_SCHEMA_VERSION, current.state.schemaVersion)
        assertTrue(current.state.expandAllSubstepsByDefault)
        assertEquals(StepDetailLevel.DETAILED, current.state.effectiveDetailLevel())
        assertFalse(current.state.mixedFractionsInAnswers)

        val v6 = """{"schemaVersion":6,"mixedFractionsInAnswers":true}"""
        val v6State = AppStateCodec.decode(v6) as AppStateDecodeResult.Ok
        assertTrue(v6State.state.mixedFractionsInAnswers)
        assertEquals(StepDetailLevel.STANDARD, v6State.state.effectiveDetailLevel())

        val v7 = """{"schemaVersion":7,"stepDetailLevel":"BRIEF"}"""
        val v7State = AppStateCodec.decode(v7) as AppStateDecodeResult.Ok
        assertEquals(StepDetailLevel.BRIEF, v7State.state.effectiveDetailLevel())
    }

    @Test
    fun schemaV8FailsClosedWithBackup() = runTest {
        val dispatcher = StandardTestDispatcher(testScheduler)
        val storage = MemoryStorage()
        val futureRaw = """{"schemaVersion": 8, "snapshot": {"root": {"children": []}}}"""
        storage.writeText(RustMathController.STORAGE_KEY, futureRaw)
        val controller = RustMathController(scope = this, solver = DummySolver(), computeDispatcher = dispatcher, storage = storage)
        advanceUntilIdle()
        assertTrue(controller.editorState.isEmpty)
        assertEquals(futureRaw, storage.readText(RustMathController.BACKUP_STORAGE_KEY))
    }

    @Test
    fun legacyLocaleIsCaseInsensitive() = runTest {
        val dispatcher = StandardTestDispatcher(testScheduler)
        val storage = MemoryStorage()
        storage.writeText(RustMathController.STORAGE_KEY, """{"schemaVersion":3,"locale":"eN"}""")
        val controller = RustMathController(scope = this, solver = DummySolver(), computeDispatcher = dispatcher, storage = storage)
        advanceUntilIdle()
        assertEquals(LocaleDto.EN, controller.locale)
    }
}
