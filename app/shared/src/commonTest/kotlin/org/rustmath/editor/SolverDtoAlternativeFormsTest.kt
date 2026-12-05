package org.rustmath.editor

import org.rustmath.model.LocaleDto
import org.rustmath.model.SolveResponse
import org.rustmath.model.SolverJson
import org.rustmath.ui.i18n.uiStringsFor
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class SolverDtoAlternativeFormsTest {
    @Test
    fun deserializesAlternativeFormsOnPrimaryAndAlternativeMethods() {
        val raw = """
            {
              "ok": true,
              "problem": "2x = 7",
              "method_id": "linear_isolate",
              "method_label": "Isolate variable",
              "answer": "7/2",
              "alternative_forms": ["3 1/2", "3.5"],
              "domain": "R",
              "steps": [],
              "alternatives": [
                {
                  "method_id": "numeric_check",
                  "method_label": "Balance",
                  "steps": [],
                  "answer": "7/2",
                  "alternative_forms": ["3 1/2", "3.5"]
                }
              ],
              "verify": { "passed": true, "step_count": 1, "overall_confidence": "proved" }
            }
        """.trimIndent()

        val decoded = SolverJson.codec.decodeFromString<SolveResponse>(raw)
        assertTrue(decoded.ok)
        assertEquals("7/2", decoded.answer)
        assertEquals(listOf("3 1/2", "3.5"), decoded.alternativeForms)
        assertEquals(1, decoded.alternatives.size)
        assertEquals(listOf("3 1/2", "3.5"), decoded.alternatives[0].alternativeForms)
    }

    @Test
    fun missingAlternativeFormsDefaultsToEmptyListForBackwardCompatibility() {
        val legacyJson = """
            {
              "ok": true,
              "problem": "x = 5",
              "method_id": "linear_isolate",
              "method_label": "Isolate",
              "answer": "5",
              "domain": "R",
              "steps": [],
              "alternatives": [
                {
                  "method_id": "alt",
                  "method_label": "Alt",
                  "steps": [],
                  "answer": "5"
                }
              ],
              "verify": { "passed": true, "step_count": 1, "overall_confidence": "proved" }
            }
        """.trimIndent()

        val decoded = SolverJson.codec.decodeFromString<SolveResponse>(legacyJson)
        assertTrue(decoded.alternativeForms.isEmpty())
        assertTrue(decoded.alternatives[0].alternativeForms.isEmpty())
    }

    @Test
    fun alternateFormsUiLabelIsLocalizedInRuAndEn() {
        assertEquals("Другой вид", uiStringsFor(LocaleDto.RU).alternateForms)
        assertEquals("Alternate forms", uiStringsFor(LocaleDto.EN).alternateForms)
    }
}
