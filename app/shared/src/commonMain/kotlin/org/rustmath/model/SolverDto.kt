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
    val areaMode: Boolean = false,
    @SerialName("deriv_order")
    val derivOrder: Int? = null,
    @SerialName("allow_complex")
    val allowComplex: Boolean = false,
    @SerialName("analysis_mode")
    val analysisMode: String? = null,
    @SerialName("preview_only")
    val previewOnly: Boolean = false,
    @SerialName("mixed_answers")
    val mixedAnswers: Boolean = false,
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
    @SerialName("formula_spans")
    val formulaSpans: List<TextSpanDto> = emptyList(),
    @SerialName("example_before_display")
    val exampleBeforeDisplay: DisplayNodeDto? = null,
    @SerialName("example_after_display")
    val exampleAfterDisplay: DisplayNodeDto? = null,
    @SerialName("example_after_spans")
    val exampleAfterSpans: List<TextSpanDto> = emptyList(),
    @SerialName("explanation_spans")
    val explanationSpans: List<TextSpanDto> = emptyList(),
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
    val kind: String = "transform",
    @SerialName("title_spans")
    val titleSpans: List<TextSpanDto> = emptyList(),
    @SerialName("summary_spans")
    val summarySpans: List<TextSpanDto> = emptyList(),
    @SerialName("before_display")
    val beforeDisplay: DisplayNodeDto? = null,
    @SerialName("after_display")
    val afterDisplay: DisplayNodeDto? = null,
    @SerialName("editor_protocol")
    val editorProtocol: String? = null,
    val detail: StepDetailDto? = null,
    val substeps: List<StepCardDto> = emptyList(),
    @SerialName("why_id")
    val whyId: String? = null,
    @SerialName("confidence_label")
    val confidenceLabel: String = "",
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
    @SerialName("answer_spans")
    val answerSpans: List<TextSpanDto> = emptyList(),
    val domain: String = "",
    val verified: Boolean = false,
    val confidence: String = "",
    @SerialName("confidence_label")
    val confidenceLabel: String = "",
    @SerialName("verified_step_count")
    val verifiedStepCount: Int = 0,
    @SerialName("substep_count")
    val substepCount: Int = 0,
    val branches: List<ConditionalBranchDto> = emptyList(),
    @SerialName("structured_sections")
    val structuredSections: List<PropertySectionDto> = emptyList(),
    @SerialName("alternative_form_spans")
    val alternativeFormSpans: List<List<TextSpanDto>> = emptyList(),
    @SerialName("domain_spans")
    val domainSpans: List<TextSpanDto> = emptyList(),
)

@Serializable
data class VerifySummaryDto(
    val passed: Boolean = false,
    @SerialName("step_count")
    val stepCount: Int = 0,
    @SerialName("overall_confidence")
    val overallConfidence: String = "none",
    @SerialName("confidence_label")
    val confidenceLabel: String = "",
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
    @SerialName("answer_spans")
    val answerSpans: List<TextSpanDto> = emptyList(),
    val verified: Boolean = false,
    val confidence: String = "",
    @SerialName("confidence_label")
    val confidenceLabel: String = "",
    @SerialName("verified_step_count")
    val verifiedStepCount: Int = 0,
    @SerialName("substep_count")
    val substepCount: Int = 0,
    val branches: List<ConditionalBranchDto> = emptyList(),
    @SerialName("structured_sections")
    val structuredSections: List<PropertySectionDto> = emptyList(),
    @SerialName("is_preview")
    val isPreview: Boolean = false,
    @SerialName("alternative_eligible_count")
    val alternativeEligibleCount: Int = 0,
    @SerialName("available_actions")
    val availableActions: List<ActionHintDto> = emptyList(),
    @SerialName("theory_cards")
    val theoryCards: Map<String, TheoryCardDto> = emptyMap(),
    @SerialName("editor_protocol")
    val editorProtocol: String = "",
    val plot: PlotDataDto? = null,
    @SerialName("alternative_form_spans")
    val alternativeFormSpans: List<List<TextSpanDto>> = emptyList(),
    @SerialName("domain_spans")
    val domainSpans: List<TextSpanDto> = emptyList(),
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
