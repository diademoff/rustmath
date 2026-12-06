package org.rustmath.editor

import kotlinx.serialization.json.JsonArray
import kotlinx.serialization.json.JsonObject
import kotlinx.serialization.json.booleanOrNull
import kotlinx.serialization.json.jsonPrimitive
import org.rustmath.bridge.NativeSolverClient
import org.rustmath.editor.engine.EditorCommand
import org.rustmath.editor.headless.HeadlessEditorSession
import org.rustmath.editor.io.ProtocolSerializer
import org.rustmath.editor.io.TextToAstParser
import org.rustmath.model.LocaleDto
import org.rustmath.model.SolveRequest
import org.rustmath.model.SolverJson
import java.io.File
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

/**
 * Cross-language protocol contract tests verifying Kotlin AST serialization, parsing, and headless
 * editing scripts against the compiled Rust engine via `protocol_contract.json`.
 */
class ProtocolContractTest {
    @Test
    fun sharedContractCorpusRoundTripsExactlyAndMatchesRustSolver() {
        val contractPath = System.getProperty("rustmath.contract.path")
        val file = if (!contractPath.isNullOrBlank()) {
            File(contractPath)
        } else {
            File("../crates/math-core/tests/fixtures/protocol_contract.json")
        }
        assertTrue(file.isFile, "Missing protocol_contract.json at ${file.absolutePath}")

        val entries = SolverJson.codec.decodeFromString<JsonArray>(file.readText())
        assertTrue(entries.size >= 50, "Expected >= 50 contract cases, got ${entries.size}")

        val failures = mutableListOf<String>()
        for (item in entries) {
            val obj = item as JsonObject
            val id = obj["id"]!!.jsonPrimitive.content
            val proto = obj["proto"]!!.jsonPrimitive.content
            val expectedKind = obj["expected_kind"]!!.jsonPrimitive.content
            val expectedAnswer = obj["expected_answer"]?.jsonPrimitive?.content
            val expectedContains = obj["expected_answer_contains"]?.jsonPrimitive?.content
            val roundtripExact = obj["roundtrip_exact"]?.jsonPrimitive?.booleanOrNull ?: true
            val skipRoundtrip = obj["skip_roundtrip"]?.jsonPrimitive?.booleanOrNull ?: false
            val script = obj["script"]?.jsonPrimitive?.content
            val skipScript = obj["skip_script"]?.jsonPrimitive?.booleanOrNull ?: false

            // 1. Original protocol parses and matches expected CoreNodeType.
            val parsed = NativeSolverClient.parse(proto)
            if (!parsed.ok || parsed.nodeKind != expectedKind) {
                failures.add("[$id] Rust parse mismatch for $proto: ok=${parsed.ok} kind=${parsed.nodeKind} err=${parsed.error}")
                continue
            }

            // 2. Display parser -> serializer round-trip preserves canonical wire form and semantics.
            val ast = TextToAstParser.parse(proto)
            val reserialized = ProtocolSerializer.serialize(ast)
            if (roundtripExact && reserialized != proto) {
                failures.add("[$id] Round-trip drift: orig=$proto vs reserialized=$reserialized")
            }
            val reparsed = NativeSolverClient.parse(reserialized)
            if (!skipRoundtrip && (!reparsed.ok || reparsed.nodeKind != expectedKind)) {
                failures.add("[$id] Re-serialized parse mismatch: $reserialized -> kind=${reparsed.nodeKind} err=${reparsed.error}")
            }
            if (skipRoundtrip && !reparsed.ok) {
                failures.add("[$id] Re-serialized failed parse: $reserialized err=${reparsed.error}")
            }

            // 3. Headless editor script (when provided) produces identical canonical protocol.
            if (script != null && !skipScript) {
                val session = HeadlessEditorSession().apply { runScript(script) }
                val emitted = session.toProtocol()
                if (emitted != proto) {
                    failures.add("[$id] Script '$script' emitted $emitted, expected $proto")
                }
            }

            // 4. Semantic answer check catches reversed argument orders (e.g. log, deriv, choose, perm).
            if (expectedAnswer != null || expectedContains != null) {
                val solvedOrig = NativeSolverClient.solve(SolveRequest(protocolInput = proto, locale = LocaleDto.EN))
                val solvedRt = if (!skipRoundtrip) {
                    NativeSolverClient.solve(SolveRequest(protocolInput = reserialized, locale = LocaleDto.EN))
                } else {
                    null
                }
                if (expectedAnswer != null) {
                    if (!solvedOrig.ok || solvedOrig.answer != expectedAnswer) {
                        failures.add("[$id] Solve mismatch for $proto: ok=${solvedOrig.ok} ans='${solvedOrig.answer}' expected='$expectedAnswer'")
                    }
                    if (solvedRt != null && (!solvedRt.ok || solvedRt.answer != expectedAnswer)) {
                        failures.add("[$id] Round-trip solve mismatch for $reserialized: ok=${solvedRt.ok} ans='${solvedRt.answer}' expected='$expectedAnswer'")
                    }
                }
                if (expectedContains != null) {
                    if (!solvedOrig.ok || expectedContains !in solvedOrig.answer) {
                        failures.add("[$id] Solve missing '$expectedContains' for $proto: ok=${solvedOrig.ok} ans='${solvedOrig.answer}'")
                    }
                    if (solvedRt != null && (!solvedRt.ok || expectedContains !in solvedRt.answer)) {
                        failures.add("[$id] Round-trip solve missing '$expectedContains' for $reserialized: ok=${solvedRt.ok} ans='${solvedRt.answer}'")
                    }
                }
            }
        }

        assertTrue(failures.isEmpty(), "Protocol contract failures (${failures.size}):\n${failures.joinToString("\n")}")
    }

    @Test
    fun completeFractionCannotBeFlattenedIntoDivisionAndCompoundUnwrapsPreserveGrouping() {
        // Complete fraction with two non-empty sides must never flatten into `÷`.
        for (script in listOf("a / b c", "x div a / b", "1 / 2 x")) {
            val s = HeadlessEditorSession().apply { runScript(script) }
            val before = s.toProtocol()
            assertFalse(s.capabilities().canUnwrap, "Complete fraction must not advertise canUnwrap for '$script'")
            s.runScript("unwrap")
            assertEquals(before, s.toProtocol(), "Unwrapping complete fraction altered meaning for '$script'")
        }

        // Unwrapping sqrt, ln, or half-empty fraction next to siblings wraps compound content in parens.
        val sqrtWrap = HeadlessEditorSession().apply { runScript("2 * sqrt a + b <- <- <- bs") }
        assertEquals("{2*(a+b)}", sqrtWrap.toProtocol())

        val lnWrap = HeadlessEditorSession().apply { runScript("2 * ln x + 1 <- <- <- bs") }
        assertEquals("{2*(x+1)}", lnWrap.toProtocol())

        val halfFrac = HeadlessEditorSession().apply { runScript("2 * ( a + b ) / bs") }
        assertEquals("{2*(a+b)}", halfFrac.toProtocol())
    }

    @Test
    fun pasteSplitsLetterDigitIdentifiersAndDecimalRejectsRightSideDuplicate() {
        // Pasting `x2 = 6` splits `x2` into `x` and `2` instead of leaking an identifier containing digits.
        val pasted = HeadlessEditorSession().apply { dispatch(EditorCommand.PasteText("x2 = 6")) }
        assertEquals("{x 2=6}", pasted.toProtocol())
        val solved = NativeSolverClient.solve(SolveRequest(pasted.toProtocol(), locale = LocaleDto.EN))
        assertTrue(solved.ok, "Solve failed: ${solved.error}")
        assertEquals("3", solved.answer)

        // Decimal insertion checks digits on both sides of the caret.
        val dec = HeadlessEditorSession().apply { runScript("1 5 . 3 <- <- <- .") }
        assertEquals("{15.3}", dec.toProtocol())
    }
}
