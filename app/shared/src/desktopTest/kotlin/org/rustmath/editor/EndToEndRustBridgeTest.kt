package org.rustmath.editor

import kotlinx.serialization.json.JsonArray
import kotlinx.serialization.json.JsonObject
import kotlinx.serialization.json.jsonPrimitive
import org.rustmath.bridge.NativeSolverClient
import org.rustmath.editor.headless.HeadlessEditorSession
import org.rustmath.editor.io.ProtocolSerializer
import org.rustmath.editor.io.TextToAstParser
import org.rustmath.model.ErrorCodeDto
import org.rustmath.model.LocaleDto
import org.rustmath.model.SolveRequest
import org.rustmath.model.SolverJson
import org.rustmath.model.extractCandidateVariables
import java.io.File
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

/**
 * End-to-end JVM integration tests driving the real compiled `librustmath_bridge.so`
 * from headless editor scenarios through `math-ffi` (`ffi_parse`, `ffi_solve_json`).
 */
class EndToEndRustBridgeTest {
    @Test
    fun bridgeLoadsAndReportsVersion() {
        val ver = NativeSolverClient.version()
        assertTrue(ver.isNotBlank() && ver != "unavailable", "Bridge version: $ver")
    }

    @Test
    fun threeStoryFractionWithCubeRoot_solvesThroughRealRustCore() {
        val s = HeadlessEditorSession()
        // Build ((16 / 2) / 2), then wrap numerator (16 / 2) under cube root -> cbrt(8) / 2 = 1
        s.runScript("16 / 2 -> / 2 up expand expand cbrt")
        val proto = s.toProtocol()
        assertEquals("{frac({root({3},{frac({16},{2})})},{2})}", proto)

        val parsed = NativeSolverClient.parse(proto)
        assertTrue(parsed.ok, "Parse failed: ${parsed.error}")

        val solved = NativeSolverClient.solve(SolveRequest(protocolInput = proto, locale = LocaleDto.RU))
        assertTrue(solved.ok, "Solve failed: ${solved.error}")
        assertEquals("1", solved.answer)
        assertTrue(solved.verify.passed)
        assertEquals("proved", solved.verify.overallConfidence)
    }

    @Test
    fun endToEndScenariosSolveAndVerifyInRuAndEn() {
        val scenarios = listOf(
            "2 x + 3 = 7" to "2",
            "x sq - 5 x + 6 = 0" to "2, 3",
            "2 / 3 -> + 5 / 6" to "3/2",
            "nroot 4 -> x -> = 2" to "16",
            "x sq - 5 x + 6 < 0" to "x ∈ (2, 3)",
            "x + y + z = 6 sys2 x - y = 0 add_row y - z = 0" to "x = 2, y = 2, z = 2",
        )

        for ((script, expectedAnswer) in scenarios) {
            val s = HeadlessEditorSession()
            s.runScript(script)
            val proto = s.toProtocol()

            val parseResp = NativeSolverClient.parse(proto)
            assertTrue(parseResp.ok, "Parse failed for '$script' -> $proto: ${parseResp.error}")

            for (locale in listOf(LocaleDto.EN, LocaleDto.RU)) {
                val resp = NativeSolverClient.solve(SolveRequest(protocolInput = proto, locale = locale))
                assertTrue(resp.ok, "Solve failed for '$script' ($locale): ${resp.error}")
                assertEquals(expectedAnswer, resp.answer, "Answer mismatch for '$script' ($locale)")
                assertTrue(resp.verify.passed)
                // Ensure every step and answer parses cleanly for 2D display rendering
                assertTrue(TextToAstParser.parse(resp.answer).size > 0)
                for (step in resp.steps) {
                    assertTrue(TextToAstParser.parse(step.before).size > 0)
                    assertTrue(TextToAstParser.parse(step.after).size > 0)
                }
            }
        }
    }

    @Test
    fun needsAssumptionCandidateExtractionResolvesParametricInequality() {
        val s = HeadlessEditorSession()
        s.runScript("x sq > a")
        val proto = s.toProtocol()

        val initial = NativeSolverClient.solve(SolveRequest(protocolInput = proto, locale = LocaleDto.RU))
        assertEquals(ErrorCodeDto.NEEDS_ASSUMPTION, initial.error?.code)
        val candidates = initial.error!!.extractCandidateVariables()
        assertTrue("x" in candidates && "a" in candidates, "Candidates: $candidates")

        val resolved = NativeSolverClient.solve(
            SolveRequest(protocolInput = proto, targetVar = "x", locale = LocaleDto.RU),
        )
        assertTrue(resolved.ok)
        assertTrue(resolved.verify.passed)
        assertTrue(resolved.answer.startsWith("если "))
    }

    @Test
    fun separatedIntegralOdePasteSolvesAndVerifiesEndToEnd() {
        val parsedAst = TextToAstParser.parse("""\int dy/y = \int (x^2+e^x) dx""")
        val proto = ProtocolSerializer.serialize(parsedAst)
        assertEquals("{integral({frac({1},{y})},{y})=integral({x^2+\\e^x},{x})}", proto)

        val parseResp = NativeSolverClient.parse(proto)
        assertTrue(parseResp.ok, "Parse failed: ${parseResp.error}")

        for (locale in listOf(LocaleDto.EN, LocaleDto.RU)) {
            val solved = NativeSolverClient.solve(SolveRequest(protocolInput = proto, locale = locale))
            assertTrue(solved.ok, "Solve failed ($locale): ${solved.error}")
            assertTrue(solved.verify.passed, "Verification failed ($locale)")
            assertEquals("proved", solved.verify.overallConfidence)
            assertTrue(solved.answer.contains("C1"), "Unexpected ODE answer ($locale): ${solved.answer}")
            assertTrue(solved.steps.size >= 3, "Expected >=3 steps ($locale), got ${solved.steps.size}")
        }
    }

    @Test
    fun inputs144CorpusParsesThroughDisplayParserAndNativeBridge() {
        val corpusPath = System.getProperty("rustmath.corpus.path")
        val file = if (!corpusPath.isNullOrBlank()) File(corpusPath) else File("../crates/math-core/tests/fixtures/inputs_144.json")
        assertTrue(file.isFile, "Missing inputs_144.json at ${file.absolutePath}")

        val entries = SolverJson.codec.decodeFromString<JsonArray>(file.readText())
        assertEquals(144, entries.size)

        var parsedCount = 0
        for (item in entries) {
            val obj = item as JsonObject
            val proto = obj["proto"]!!.jsonPrimitive.content
            // 1. Native Rust bridge parses every entry cleanly
            val rustParsed = NativeSolverClient.parse(proto)
            assertTrue(rustParsed.ok, "Rust failed on $proto: ${rustParsed.error}")
            // 2. Our 2D AST parser parses every entry without throwing and produces a non-empty tree
            val ast = TextToAstParser.parse(proto)
            assertTrue(ast.size > 0, "Empty AST for $proto")
            // 3. Re-serializing produces a non-empty string without throwing
            assertTrue(ProtocolSerializer.serialize(ast).isNotEmpty())
            parsedCount++
        }
        assertEquals(144, parsedCount)
    }

    @Test
    fun fuzzUserKeyboardSessionsFeedRealRustParserWithoutPanics() {
        val rng = kotlin.random.Random(seed = 0xCAFEBABEL)
        val keys = listOf(
            "1", "2", "3", "x", "y", "+", "-", "*", "=", "<",
            "/", "sqrt", "cbrt", "sq", "^", "(", ")", "abs", "ln",
            "<-", "->", "up", "down", "expand", "shrink", "slurp", "unwrap",
            "swap_frac", "to_cbrt", "bs", "undo", "redo",
        )
        var readyVerifiedByRust = 0
        repeat(400) {
            val s = HeadlessEditorSession()
            repeat(20 + rng.nextInt(15)) {
                s.runScript(keys[rng.nextInt(keys.size)])
                val v = s.validation()
                if (v is org.rustmath.editor.model.InputValidation.Ready) {
                    val parsed = NativeSolverClient.parse(v.protocol)
                    // Must never panic or fail JSON decoding; track genuinely valid Rust-parsed inputs
                    if (parsed.ok) readyVerifiedByRust++
                }
            }
        }
        assertTrue(readyVerifiedByRust > 200, "Expected >200 Rust-verified fuzz states, got $readyVerifiedByRust")
    }

    @Test
    fun jniLiveParseAndSolveLatencyWithinBudget() {
        // Warm up JIT + Rust lazy catalogs
        repeat(5) {
            NativeSolverClient.parse("{x^2-5x+6=0}")
            NativeSolverClient.solve(SolveRequest("{x^2-5x+6=0}", locale = LocaleDto.RU))
        }

        val parseStart = System.nanoTime()
        repeat(100) {
            val r = NativeSolverClient.parse("{frac({root({3},{frac({a+b},{c})})},{d})}")
            assertTrue(r.ok)
        }
        val parseAvgMs = (System.nanoTime() - parseStart) / 1_000_000.0 / 100.0

        val solveStart = System.nanoTime()
        repeat(50) {
            val r = NativeSolverClient.solve(SolveRequest("{x^2-5x+6=0}", locale = LocaleDto.RU))
            assertTrue(r.ok)
        }
        val solveAvgMs = (System.nanoTime() - solveStart) / 1_000_000.0 / 50.0

        println("JNI avg latency -> parse: ${"%.3f".format(parseAvgMs)} ms, solve(quadratic): ${"%.3f".format(solveAvgMs)} ms")
        assertTrue(parseAvgMs < 20.0, "parse avg too slow: $parseAvgMs ms")
        assertTrue(solveAvgMs < 20.0, "solve avg too slow: $solveAvgMs ms")
    }
}
