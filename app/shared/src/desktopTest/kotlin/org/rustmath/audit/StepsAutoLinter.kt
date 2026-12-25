package org.rustmath.audit

import kotlinx.serialization.Serializable
import org.rustmath.export.LatexDisplayFormatter
import org.rustmath.model.DisplayNodeDto
import org.rustmath.model.DisplayNodeKindDto
import org.rustmath.model.LocaleDto
import org.rustmath.model.SolveResponse
import org.rustmath.model.StepCardDto
import org.rustmath.model.StepDetailDto
import org.rustmath.model.TextSpanDto
import org.rustmath.ui.i18n.uiStringsFor
import org.rustmath.ui.screens.hasSubstantiveWhy
import org.rustmath.ui.screens.resolveTheory
import org.rustmath.ui.screens.steps.InlineStepFigure
import org.rustmath.ui.screens.steps.StepSlide
import org.rustmath.ui.screens.steps.StepSpineMapper
import org.rustmath.ui.screens.steps.buildMethodOptions
import kotlin.math.abs

@Serializable
data class LintFinding(
    val code: String,
    val severity: String,
    val location: String,
    val message: String,
)

/**
 * Deterministic contract linter for [SolveResponse] and rendered [StepsScreen] spine rows.
 */
object StepsAutoLinter {
    // Compare user-facing prose by location, excluding math nodes and transcript headings.
    internal fun visibleProse(response: SolveResponse, locale: LocaleDto): Map<String, String> = buildMap {
        fun spans(key: String, parts: List<TextSpanDto>, fallback: String = "") {
            put(key, if (parts.isEmpty()) fallback else
                parts.filterIsInstance<TextSpanDto.Text>().joinToString(" ") { it.text })
        }
        response.availableActions.forEach { put("action.${it.id}", it.label) }
        if (!response.ok) {
            put("error", response.error?.message.orEmpty())
            return@buildMap
        }
        val strings = uiStringsFor(locale)
        put("ui.steps", strings.stepsTitle)
        put("ui.answer", strings.answerLabel)
        put("ui.why", strings.whyButton)
        val methods = buildMethodOptions(response)
        methods.forEach { put("method.${it.methodId}", it.label) }
        val active = methods.first()
        spans("answer", active.answerSpans)
        spans("domain", active.domainSpans)
        active.alternativeFormSpans.forEachIndexed { i, parts -> spans("alternative.$i", parts) }
        active.structuredSections.forEach { section ->
            put("section.${section.id}", section.title)
            section.rows.forEachIndexed { index, row ->
                val key = "section.${section.id}.$index"
                put(key, row.label)
                spans("$key.value", row.valueSpans)
            }
        }
        active.branches.forEachIndexed { i, branch ->
            spans("branch.$i.condition", branch.conditionSpans)
            spans("branch.$i.answer", branch.answerSpans)
            spans("branch.$i.domain", branch.domainSpans)
        }
        StepSpineMapper.buildRows(active.steps, response.theoryCards).forEachIndexed { i, row ->
            spans("step.$i.summary", row.collapsedSummarySpans)
            row.slides.forEachIndexed { j, slide ->
                val key = "step.$i.$j"
                spans(key, slide.descriptionSpans, slide.descriptionText)
                spans("$key.summary", slide.summarySpans)
                slide.whyStep?.let { resolveTheory(it, response.theoryCards) }?.let {
                    spans("$key.why", it.explanationSpans, it.explanation)
                }
            }
        }
    }

    fun lint(response: SolveResponse, locale: LocaleDto): List<LintFinding> {
        val findings = mutableListOf<LintFinding>()
        if (!response.ok) {
            val errMsg = response.error?.message.orEmpty()
            checkLocaleLeak(errMsg, locale, "error.message", findings)
            return findings
        }
        val methods = buildMethodOptions(response)
        val active = methods.firstOrNull() ?: return findings
        val rows = StepSpineMapper.buildRows(active.steps, response.theoryCards)

        checkSpans(active.answerSpans, locale, "footer.answer", findings)
        checkSpans(active.domainSpans, locale, "footer.domain", findings)
        checkLocaleLeak(active.label, locale, "method.label", findings)

        checkShallowBlackBox(active.methodId, rows, findings)

        var prevRuleId: String? = null
        var prevDesc: String? = null
        rows.forEachIndexed { rIdx, row ->
            val stepTag = "step_${rIdx + 1}"
            val desc = renderSpanPlain(row.collapsedDescriptionSpans).ifBlank { row.collapsedDescriptionText }.trim()
            val rule = row.step.ruleId
            if (prevRuleId != null && rule == prevRuleId && desc.isNotBlank() && desc == prevDesc &&
                rule !in ITERATIVE_RULE_ALLOWLIST
            ) {
                findings.add(
                    LintFinding(
                        "LINT_DUPLICATE_STEP_DESC",
                        "P2",
                        stepTag,
                        "Consecutive steps repeat identical rule '$rule' and description '$desc'",
                    ),
                )
            }
            prevRuleId = rule
            prevDesc = desc
            row.slides.forEachIndexed { sIdx, slide ->
                val loc = if (row.slides.size > 1) "${stepTag}.slide_${sIdx + 1}" else stepTag
                lintSlide(slide, response, locale, loc, findings)
            }
        }
        return findings
    }

    /** Evaluates whether visual layout complexity or lint findings warrant a Skia PNG snapshot. */
    fun shouldRenderPng(
        response: SolveResponse,
        findings: List<LintFinding>,
        caseId: String,
    ): List<String> {
        val triggers = mutableListOf<String>()
        if (response.plot != null) triggers.add("has_plot")
        if (findings.any { it.code == "LINT_DISPLAY_FALLBACK" || it.code == "LINT_SIGN_ARTIFACT" }) {
            triggers.add("display_or_sign_lint")
        }
        val allSteps = response.steps + response.steps.flatMap { it.substeps }
        if (allSteps.any { it.detail is StepDetailDto.SignChart || it.detail is StepDetailDto.CaseSplit }) {
            triggers.add("sign_chart_or_case_split")
        }
        val displays = allSteps.flatMap { listOfNotNull(it.beforeDisplay, it.afterDisplay) }
        if (displays.any { hasDeepFracOrMatrix(it, fracDepth = 0) }) {
            triggers.add("deep_frac_or_matrix")
        }
        if (displays.any { LatexDisplayFormatter.node(it).length > 96 }) {
            triggers.add("wide_formula")
        }
        if (abs(caseId.hashCode()) % 10 == 0) {
            triggers.add("spot_check_10pct")
        }
        return triggers
    }

    private fun lintSlide(
        slide: StepSlide,
        response: SolveResponse,
        locale: LocaleDto,
        loc: String,
        out: MutableList<LintFinding>,
    ) {
        if (slide.descriptionSpans.isNotEmpty()) {
            checkSpans(slide.descriptionSpans, locale, "$loc.description", out)
        } else {
            checkPlaintextLeak(slide.descriptionText, "$loc.description", out)
            checkLocaleLeak(slide.descriptionText, locale, "$loc.description", out)
            checkDuplicateWords(slide.descriptionText, "$loc.description", out)
        }
        checkSpans(slide.summarySpans, locale, "$loc.summary", out)

        if (!slide.isConclusion && (slide.beforeDisplay == null || slide.afterDisplay == null)) {
            out.add(LintFinding("LINT_DISPLAY_FALLBACK", "P2", loc, "Missing structured DisplayNodeDto (UI falls back to text parsing)"))
        }

        val beforeTex = slide.beforeDisplay?.let(LatexDisplayFormatter::node) ?: slide.beforeText
        val afterTex = slide.afterDisplay?.let(LatexDisplayFormatter::node) ?: slide.afterText
        checkSignArtifact(beforeTex, "$loc.before", out)
        checkSignArtifact(afterTex, "$loc.after", out)

        val normBefore = normalizeFormula(beforeTex)
        val normAfter = normalizeFormula(afterTex)
        if (!slide.isConclusion && normBefore.isNotEmpty() && normBefore == normAfter &&
            slide.inlineFigure == null && slide.drilldown == null
        ) {
            out.add(LintFinding("LINT_NOOP_STEP", "P2", loc, "Identical before/after ('$beforeTex') with no figure or drilldown"))
        }

        val summaryTex = renderSpanPlain(slide.summarySpans)
        if (slide.isConclusion && normBefore.isNotEmpty() && normBefore == normAfter &&
            normalizeFormula(summaryTex) == normBefore &&
            slide.inlineFigure == null && slide.drilldown == null
        ) {
            out.add(LintFinding("LINT_OPAQUE_CONCLUSION", "P1", loc, "Conclusion step repeats '$beforeTex' in before/after/summary with no calculations or drilldown"))
        }

        val calcLines = when (val detail = slide.sourceStep.detail) {
            is StepDetailDto.Calculations -> detail.lines
            else -> emptyList()
        }
        calcLines.forEachIndexed { cIdx, line ->
            if (line.lhs == null && line.formula == null && line.chain.size <= 1 &&
                !isStatement(line.chain.singleOrNull())
            ) {
                out.add(
                    LintFinding(
                        "LINT_BARE_CALC_LINE",
                        "P1",
                        "$loc.calc[$cIdx]",
                        "Calculation line displays a bare value with no '=' equation or label",
                    ),
                )
            }
        }

        if (!slide.isConclusion && slide.beforeDisplay != null && slide.afterDisplay != null &&
            normBefore != normAfter &&
            !hasAnyDiffRole(slide.beforeDisplay) && !hasAnyDiffRole(slide.afterDisplay)
        ) {
            out.add(LintFinding("LINT_MISSING_DIFF", "P3", loc, "Algebraic rewrite has no DiffRoleDto highlight annotations"))
        }

        val whyStep = slide.whyStep
        if (whyStep != null && hasSubstantiveWhy(whyStep, response.theoryCards)) {
            val theory = resolveTheory(whyStep, response.theoryCards)
            val expText = theory?.let { renderSpanPlain(it.explanationSpans).ifBlank { it.explanation } }.orEmpty().trim()
            val formulaText = theory?.let { renderSpanPlain(it.formulaSpans).ifBlank { it.formula } }.orEmpty().trim()
            val titleText = renderSpanPlain(slide.descriptionSpans).ifBlank { slide.descriptionText }.trim()
            if ((expText.isBlank() && formulaText.isBlank()) || (expText.equals(titleText, ignoreCase = true) && formulaText.isBlank())) {
                out.add(LintFinding("LINT_DEAD_WHY", "P1", "$loc.why", "Visible Why? sheet has blank or verbatim-duplicate content"))
            }
            if (theory != null) {
                checkSpans(theory.explanationSpans, locale, "$loc.why.explanation", out)
                if (theory.explanationSpans.isEmpty()) {
                    checkLocaleLeak(theory.explanation, locale, "$loc.why.explanation", out)
                    checkDuplicateWords(theory.explanation, "$loc.why.explanation", out)
                }
            }
        }
    }

    private fun checkSpans(spans: List<TextSpanDto>, locale: LocaleDto, loc: String, out: MutableList<LintFinding>) {
        spans.forEachIndexed { idx, span ->
            when (span) {
                is TextSpanDto.Text -> {
                    checkPlaintextLeak(span.text, "$loc[$idx]", out)
                    checkLocaleLeak(span.text, locale, "$loc[$idx]", out)
                    checkDuplicateWords(span.text, "$loc[$idx]", out)
                }
                is TextSpanDto.Math -> checkSignArtifact(LatexDisplayFormatter.node(span.display), "$loc[$idx]", out)
            }
        }
    }

    private fun checkPlaintextLeak(text: String, loc: String, out: MutableList<LintFinding>) {
        if (text.isBlank()) return
        val hit = PLAINTEXT_MATH_REGEX.find(text) ?: return
        out.add(LintFinding("LINT_PLAINTEXT_LEAK", "P1", loc, "Raw formula syntax '${hit.value}' inside prose text '$text'"))
    }

    private fun checkLocaleLeak(text: String, locale: LocaleDto, loc: String, out: MutableList<LintFinding>) {
        if (text.isBlank()) return
        val leak = when {
            locale != LocaleDto.RU && CYRILLIC_REGEX.containsMatchIn(text) -> "Cyrillic characters"
            locale == LocaleDto.RU -> EN_PROSE_LEAK_REGEX.find(text)?.let { "Untranslated English phrase '${it.value}'" } ?: return
            locale != LocaleDto.EN && EN_INSTRUCTION.containsMatchIn(text) -> "Untranslated English instruction"
            else -> return
        }
        out.add(LintFinding("LINT_LOCALE_LEAK", "P1", loc, "$leak in $locale output: '$text'"))
    }

    private fun checkDuplicateWords(text: String, loc: String, out: MutableList<LintFinding>) {
        if (text.isBlank()) return
        val hit = DUPLICATE_PHRASE_REGEX.find(text) ?: return
        out.add(LintFinding("LINT_DUPLICATE_WORDS", "P1", loc, "Repeated phrase '${hit.value}' in '$text'"))
    }

    internal fun isStatement(value: DisplayNodeDto?): Boolean = when (val node = value?.node) {
        is DisplayNodeKindDto.Rel -> true
        is DisplayNodeKindDto.Stack -> node.rows.isNotEmpty() && node.rows.all(::isStatement)
        else -> false
    }

    internal fun checkSignArtifact(formula: String, loc: String, out: MutableList<LintFinding>) {
        if (formula.isBlank()) return
        val hit = SIGN_ARTIFACT_REGEX.find(formula) ?: return
        out.add(LintFinding("LINT_SIGN_ARTIFACT", "P2", loc, "Typography artifact '${hit.value}' in '$formula'"))
    }

    private fun hasAnyDiffRole(node: DisplayNodeDto): Boolean {
        if (node.diff != null) return true
        return childNodes(node).any(::hasAnyDiffRole)
    }

    private fun hasDeepFracOrMatrix(node: DisplayNodeDto, fracDepth: Int): Boolean = when (val k = node.node) {
        is DisplayNodeKindDto.Matrix, is DisplayNodeKindDto.Stack -> true
        is DisplayNodeKindDto.Frac -> if (fracDepth + 1 >= 2) true else {
            hasDeepFracOrMatrix(k.num, fracDepth + 1) || hasDeepFracOrMatrix(k.den, fracDepth + 1)
        }
        else -> childNodes(node).any { hasDeepFracOrMatrix(it, fracDepth) }
    }

    private fun childNodes(node: DisplayNodeDto): List<DisplayNodeDto> = when (val k = node.node) {
        is DisplayNodeKindDto.Atom -> emptyList()
        is DisplayNodeKindDto.Sub -> listOf(k.base, k.index)
        is DisplayNodeKindDto.Unary -> listOf(k.arg)
        is DisplayNodeKindDto.PlusMinus -> listOf(k.left, k.right)
        is DisplayNodeKindDto.Add -> k.terms
        is DisplayNodeKindDto.Mul -> k.factors
        is DisplayNodeKindDto.Frac -> listOf(k.num, k.den)
        is DisplayNodeKindDto.Mixed -> listOf(k.whole, k.num, k.den)
        is DisplayNodeKindDto.Pow -> listOf(k.base, k.exp)
        is DisplayNodeKindDto.Root -> listOfNotNull(k.degree, k.radicand)
        is DisplayNodeKindDto.Delimited -> listOf(k.inner)
        is DisplayNodeKindDto.Func -> listOfNotNull(k.base, k.exp) + k.args
        is DisplayNodeKindDto.Deriv -> listOf(k.body)
        is DisplayNodeKindDto.Prime -> listOf(k.base)
        is DisplayNodeKindDto.Limit -> listOf(k.point, k.body)
        is DisplayNodeKindDto.Integral -> listOfNotNull(k.lower, k.upper, k.body)
        is DisplayNodeKindDto.EvalBar -> listOf(k.body, k.lower, k.upper)
        is DisplayNodeKindDto.Sigma -> listOf(k.lower, k.upper, k.body)
        is DisplayNodeKindDto.Matrix -> k.rows.flatten()
        is DisplayNodeKindDto.Stack -> k.rows
        is DisplayNodeKindDto.IntervalSet -> emptyList()
        is DisplayNodeKindDto.Binom -> listOf(k.n, k.r)
        is DisplayNodeKindDto.Rel -> listOf(k.left, k.right)
    }

    private fun normalizeFormula(raw: String): String = raw.replace(Regex("\\s+"), "")

    private fun renderSpanPlain(spans: List<TextSpanDto>): String = spans.joinToString("") { span ->
        when (span) {
            is TextSpanDto.Text -> span.text
            is TextSpanDto.Math -> LatexDisplayFormatter.node(span.display)
        }
    }

    private fun checkShallowBlackBox(
        methodId: String,
        rows: List<org.rustmath.ui.screens.steps.VerticalStepRowModel>,
        out: MutableList<LintFinding>,
    ) {
        if (rows.size != 1) return
        val only = rows.first()
        val skippedExpansion = only.step.ruleId == "kernel_eval_exact_arith" &&
            only.step.before.count { it == '^' } >= 2 && only.step.before.any { it.isLetter() }
        if (!skippedExpansion && methodId !in RATCHETED_MULTI_STEP_METHODS) return
        if (only.slides.size > 1) return
        val slide = only.slides.firstOrNull() ?: return
        if (slide.inlineFigure != null || slide.drilldown != null) return
        val beforeTex = slide.beforeDisplay?.let(LatexDisplayFormatter::node) ?: slide.beforeText
        if (COMPOUND_OP_REGEX.containsMatchIn(beforeTex)) {
            out.add(
                LintFinding(
                    "LINT_SHALLOW_BLACKBOX",
                    "P1",
                    "step_1",
                    "Ratcheted method '$methodId' collapsed compound problem '$beforeTex' into a single opaque step with no calculations or drilldown",
                ),
            )
        }
    }

    private val RATCHETED_MULTI_STEP_METHODS = setOf(
        // Wave 1 enrolled methods
        "complex_arith",
        "complex_poly_roots",
        "quadratic_completing_square",
        "quadratic_formula",
        // Wave 2 enrolled methods
        "inequality_sign_chart",
        "inequality_abs_split",
        "inequality_transcendental",
        "trig_equation",
        "trig_inequality",
        "system_nonlinear",
        "parametric_standard",
        "inequality_parametric",
        "absolute_eq_split",
        // Wave 3 enrolled methods
        "integral_substitution",
        "integral_by_parts",
        "integral_partial_fractions",
        "integral_definite",
        "integral_improper",
        "ode_first_order",
        "ode_second_order",
        "function_analyze",
        // Wave 4 enrolled methods
        "conic_classify",
        "series_convergence",
        "taylor_expand",
        "combinatorics_eval",
        "vector_ops",
        "matrix_det",
        "matrix_eigen",
        "matrix_lu",
        "matrix_qr",
    )
    private val COMPOUND_OP_REGEX = Regex("""\^|\\frac|\\cdot|\)\s*\(|\\sqrt""")
    private val ITERATIVE_RULE_ALLOWLIST = setOf(
        "matrix_inverse_eval",
        "eval_exact",
        "arith_eval",
        "frac_reduce",
        "combine_like_terms",
        "distribute_mul",
        "limit_lhopital",
        "deriv_higher",
        "deriv_higher_order",
    )
    private val PLAINTEXT_MATH_REGEX = Regex("""\b(?:sqrt|frac|mfrac|root2|sigma_def|integral_def|derivation_diff|mat_row)\(|<=|>=|!=|\^[\d(]|\{[^{}]*\}|\\e\b""")
    private val CYRILLIC_REGEX = Regex("""[А-Яа-яЁё]""")
    private val EN_INSTRUCTION = Regex(
        """\b(?:solve the|both sides|like terms|no real solutions|quadratic formula|differentiate|simplify|the equation|invalid input)\b""",
        RegexOption.IGNORE_CASE,
    )
    private val EN_PROSE_LEAK_REGEX = Regex("""\b(?:Solve|Substitute|Factor|Divide both sides|Multiply both sides|Simplify|Collect like terms|Domain|No real solutions|Quadratic formula|Integrate|Differentiate|Evaluate|Verify)\b""")
    private val SIGN_ARTIFACT_REGEX = Regex("""\+\s*-|-\s*-|\\cdot\s*-|\b1\s*\\cdot\s*[a-zA-Z]|\\e\b|(?<!\\cdot )\b0\s*\+\s*""")
    private val DUPLICATE_PHRASE_REGEX = Regex("""\b([a-zA-Zа-яА-ЯёЁ]{3,}(?:\s+[a-zA-Zа-яА-ЯёЁ]{2,}){0,3})\s+\1\b""", RegexOption.IGNORE_CASE)
}
