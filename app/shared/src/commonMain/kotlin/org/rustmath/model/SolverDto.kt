package org.rustmath.model

import kotlinx.serialization.SerialName
import kotlinx.serialization.Serializable
import kotlinx.serialization.json.Json

@Serializable
enum class LocaleDto {
    @SerialName("en")
    EN,

    @SerialName("ru")
    RU,
}

@Serializable
enum class ErrorCodeDto {
    @SerialName("parse_error")
    PARSE_ERROR,

    @SerialName("out_of_scope")
    OUT_OF_SCOPE,

    @SerialName("needs_assumption")
    NEEDS_ASSUMPTION,

    @SerialName("step_limit_exceeded")
    STEP_LIMIT_EXCEEDED,

    @SerialName("verification_failed")
    VERIFICATION_FAILED,

    @SerialName("internal_render_error")
    INTERNAL_RENDER_ERROR,
}

@Serializable
data class SolveRequest(
    @SerialName("protocol_input")
    val protocolInput: String,
    @SerialName("target_var")
    val targetVar: String? = null,
    @SerialName("system_vars")
    val systemVars: List<String>? = null,
    val method: String? = null,
    val locale: LocaleDto = LocaleDto.EN,
    @SerialName("area_mode")
    val areaMode: Boolean? = null,
    @SerialName("deriv_order")
    val derivOrder: Int? = null,
)

@Serializable
data class TheoryCardDto(
    @SerialName("rule_id")
    val ruleId: String = "",
    val formula: String = "",
    val explanation: String = "",
    @SerialName("example_before")
    val exampleBefore: String = "",
    @SerialName("example_after")
    val exampleAfter: String = "",
)

@Serializable
data class StepCardDto(
    val index: Int = 0,
    @SerialName("rule_id")
    val ruleId: String = "",
    @SerialName("explain_key")
    val explainKey: String = "",
    val text: String = "",
    val before: String = "",
    val after: String = "",
    val verified: Boolean = false,
    val confidence: String = "none",
    val why: TheoryCardDto? = null,
)

@Serializable
data class AlternativeDto(
    @SerialName("method_id")
    val methodId: String = "",
    @SerialName("method_label")
    val methodLabel: String = "",
    val steps: List<StepCardDto> = emptyList(),
    val answer: String = "",
    @SerialName("alternative_forms")
    val alternativeForms: List<String> = emptyList(),
)

@Serializable
data class VerifySummaryDto(
    val passed: Boolean = false,
    @SerialName("step_count")
    val stepCount: Int = 0,
    @SerialName("overall_confidence")
    val overallConfidence: String = "none",
)

@Serializable
data class SolveErrorDto(
    val code: ErrorCodeDto = ErrorCodeDto.PARSE_ERROR,
    val message: String = "",
    val detail: String = "",
)

@Serializable
data class SolveResponse(
    val ok: Boolean = false,
    val problem: String = "",
    @SerialName("method_id")
    val methodId: String = "",
    @SerialName("method_label")
    val methodLabel: String = "",
    val answer: String = "",
    @SerialName("alternative_forms")
    val alternativeForms: List<String> = emptyList(),
    val domain: String = "",
    val steps: List<StepCardDto> = emptyList(),
    val alternatives: List<AlternativeDto> = emptyList(),
    val verify: VerifySummaryDto = VerifySummaryDto(),
    val error: SolveErrorDto? = null,
)

@Serializable
data class ParseResponse(
    val ok: Boolean = false,
    @SerialName("canonical_display")
    val canonicalDisplay: String? = null,
    @SerialName("node_kind")
    val nodeKind: String? = null,
    @SerialName("contains_opaque")
    val containsOpaque: Boolean = false,
    val error: SolveErrorDto? = null,
)

object SolverJson {
    val codec: Json = Json {
        ignoreUnknownKeys = true
        encodeDefaults = true
        explicitNulls = false
        isLenient = false
    }
}

/**
 * Extracts candidate variable names from a `NeedsAssumption` error detail string
 * such as `"ambiguous_target_var: a, x"`.
 */
fun SolveErrorDto.extractCandidateVariables(): List<String> {
    if (code != ErrorCodeDto.NEEDS_ASSUMPTION) return emptyList()
    val afterColon = detail.substringAfter(':', missingDelimiterValue = detail)
    return afterColon
        .split(',')
        .map { it.trim() }
        .filter { it.isNotEmpty() && it.all { ch -> ch.isLetterOrDigit() || ch == '_' } }
        .distinct()
}
