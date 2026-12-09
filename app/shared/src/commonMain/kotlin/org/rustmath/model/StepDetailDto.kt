package org.rustmath.model

import kotlinx.serialization.SerialName
import kotlinx.serialization.Serializable
import kotlinx.serialization.json.JsonClassDiscriminator

@Serializable
enum class BranchConnectorDto {
    @SerialName("or")
    OR,

    @SerialName("and")
    AND,
}

@Serializable
enum class RootVerdictDto {
    @SerialName("valid")
    VALID,

    @SerialName("extraneous_mismatch")
    EXTRANEOUS_MISMATCH,

    @SerialName("domain_violation")
    DOMAIN_VIOLATION,
}

@Serializable
enum class SignValueDto {
    @SerialName("pos")
    POS,

    @SerialName("neg")
    NEG,

    @SerialName("undefined")
    UNDEFINED,
}

@Serializable
data class CalcLineDto(
    val lhs: DisplayNodeDto? = null,
    val formula: DisplayNodeDto? = null,
    val chain: List<DisplayNodeDto> = emptyList(),
    val indeterminate: String? = null,
    val confidence: String = "",
    @SerialName("confidence_label") val confidenceLabel: String = "",
    @SerialName("indeterminate_display") val indeterminateDisplay: DisplayNodeDto? = null,
)

@Serializable
data class DomainGuardItemDto(
    val constraint: DisplayNodeDto,
    val simplified: List<DisplayNodeDto> = emptyList(),
)

@Serializable
data class RootCheckItemDto(
    val candidate: DisplayNodeDto,
    @SerialName("lhs_eval") val lhsEval: DisplayNodeDto? = null,
    @SerialName("rhs_eval") val rhsEval: DisplayNodeDto? = null,
    @SerialName("violated_guard") val violatedGuard: DisplayNodeDto? = null,
    val verdict: RootVerdictDto = RootVerdictDto.VALID,
)

@Serializable
data class CriticalPointDto(
    val value: DisplayNodeDto,
    @SerialName("is_pole") val isPole: Boolean = false,
    val included: Boolean = false,
    val multiplicity: Int = 1,
)

@Serializable
data class SignIntervalDto(
    val lower: EndpointDto,
    val upper: EndpointDto,
    @SerialName("test_point") val testPoint: DisplayNodeDto? = null,
    @SerialName("test_value") val testValue: DisplayNodeDto? = null,
    val sign: SignValueDto = SignValueDto.POS,
    val selected: Boolean = false,
)

@Serializable
data class SignChartDto(
    @SerialName("var") val variable: String,
    val points: List<CriticalPointDto> = emptyList(),
    val intervals: List<SignIntervalDto> = emptyList(),
)

@Serializable
data class SubProofDto(
    @SerialName("problem_display") val problemDisplay: DisplayNodeDto,
    @SerialName("method_id") val methodId: String = "",
    @SerialName("method_label") val methodLabel: String = "",
    val steps: List<StepCardDto> = emptyList(),
    @SerialName("answer_spans") val answerSpans: List<TextSpanDto> = emptyList(),
    val domain: String = "",
    val confidence: String = "",
    @SerialName("confidence_label") val confidenceLabel: String = "",
    @SerialName("domain_spans") val domainSpans: List<TextSpanDto> = emptyList(),
)

@Serializable
@JsonClassDiscriminator("k")
sealed interface CaseItemDto {
    @Serializable
    @SerialName("branch")
    data class Branch(val guard: DisplayNodeDto? = null, val subproof: SubProofDto) : CaseItemDto

    @Serializable
    @SerialName("group")
    data class Group(val guard: List<TextSpanDto> = emptyList(), val children: List<CaseItemDto> = emptyList()) : CaseItemDto

    @Serializable
    @SerialName("conditional_leaf")
    data class ConditionalLeaf(@SerialName("branch_index") val branchIndex: Int) : CaseItemDto
}

@Serializable
@JsonClassDiscriminator("k")
sealed interface StepDetailDto {
    @Serializable
    @SerialName("calculations")
    data class Calculations(val lines: List<CalcLineDto> = emptyList()) : StepDetailDto

    @Serializable
    @SerialName("domain_guards")
    data class DomainGuards(val items: List<DomainGuardItemDto> = emptyList()) : StepDetailDto

    @Serializable
    @SerialName("sub_proof")
    data class SubProof(val proof: SubProofDto) : StepDetailDto

    @Serializable
    @SerialName("case_split")
    data class CaseSplit(
        val connector: BranchConnectorDto = BranchConnectorDto.OR,
        val items: List<CaseItemDto> = emptyList(),
    ) : StepDetailDto

    @Serializable
    @SerialName("root_checks")
    data class RootChecks(val checks: List<RootCheckItemDto> = emptyList()) : StepDetailDto

    @Serializable
    @SerialName("sign_chart")
    data class SignChart(val chart: SignChartDto) : StepDetailDto
}

@Serializable
data class ConditionalBranchDto(
    @SerialName("condition_spans") val conditionSpans: List<TextSpanDto> = emptyList(),
    val steps: List<StepCardDto> = emptyList(),
    @SerialName("answer_spans") val answerSpans: List<TextSpanDto> = emptyList(),
    val domain: String = "",
    val confidence: String = "",
    @SerialName("confidence_label") val confidenceLabel: String = "",
    @SerialName("domain_spans") val domainSpans: List<TextSpanDto> = emptyList(),
)

@Serializable
data class PropertyRowDto(
    val label: String,
    @SerialName("value_spans") val valueSpans: List<TextSpanDto> = emptyList(),
)

@Serializable
data class PropertySectionDto(
    val id: String = "",
    val title: String = "",
    val rows: List<PropertyRowDto> = emptyList(),
)

@Serializable
data class SolveModePatchDto(
    val method: String? = null,
    @SerialName("allow_complex") val allowComplex: Boolean? = null,
    @SerialName("analysis_mode") val analysisMode: String? = null,
    @SerialName("area_mode") val areaMode: Boolean? = null,
    @SerialName("deriv_order") val derivOrder: Int? = null,
    @SerialName("clear_target_var") val clearTargetVar: Boolean = false,
    @SerialName("clear_analysis_mode") val clearAnalysisMode: Boolean = false,
    @SerialName("clear_method") val clearMethod: Boolean = false,
)

@Serializable
data class ActionHintDto(
    val id: String = "",
    val label: String = "",
    val active: Boolean = false,
    val patch: SolveModePatchDto = SolveModePatchDto(),
)
