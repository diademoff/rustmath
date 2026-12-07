package org.rustmath.export

import org.rustmath.model.DisplayNodeDto
import org.rustmath.model.SolveResponse
import org.rustmath.model.StepCardDto
import org.rustmath.model.TextSpanDto
import org.rustmath.ui.i18n.UiStrings

/** Deterministic plain-text, Markdown, and LaTeX exports of a solved response. */
object SolutionExporter {
    fun exportUnicode(response: SolveResponse, methodIndex: Int, strings: UiStrings): String {
        val method = methodOf(response, methodIndex)
        return buildString {
            appendLine(response.problem)
            appendLine("${strings.answerLabel}: ${method.answer}")
            if (method.alternativeForms.isNotEmpty()) {
                appendLine("${strings.alternateForms}: ${method.alternativeForms.joinToString(" · ")}")
            }
            if (method.domain.isNotBlank()) appendLine("${strings.domainLabel}: ${method.domain}")
            if (method.steps.isNotEmpty()) appendLine()
            method.steps.forEach { step ->
                appendLine("${step.index + 1}. ${unicodeStep(step)}")
            }
        }.trim()
    }

    fun exportMarkdown(response: SolveResponse, methodIndex: Int, strings: UiStrings): String {
        val method = methodOf(response, methodIndex)
        return buildString {
            appendLine("## ${method.label}")
            appendLine()
            appendMathBlock(problemLatex(response, method))
            appendLine("**${strings.answerLabel}:**")
            appendLine()
            appendLine(answerLatex(method))
            appendLine()
            if (method.alternativeForms.isNotEmpty()) {
                appendLine("${strings.alternateForms}: ${method.alternativeForms.joinToString(" · ")}")
                appendLine()
            }
            val badge = verificationBadge(method, strings)
            if (badge.isNotBlank()) {
                appendLine(badge)
                appendLine()
            }
            if (method.domain.isNotBlank()) {
                appendLine("${strings.domainLabel}: ${method.domain}")
                appendLine()
            }
            method.steps.forEach { step ->
                appendLine("${step.index + 1}. ${step.text}")
                appendLine()
                if (isTransition(step)) {
                    appendMathBlock("${stepSideLatex(step.beforeDisplay, step.before)} \\rightarrow ${stepSideLatex(step.afterDisplay, step.after)}")
                }
            }
        }.trim()
    }

    fun exportLatex(response: SolveResponse, methodIndex: Int, strings: UiStrings): String {
        val method = methodOf(response, methodIndex)
        return buildString {
            appendLine("% ${LatexDisplayFormatter.escape(method.label)}")
            appendLine("\\section*{${LatexDisplayFormatter.escape(method.label)}}")
            appendLine()
            appendLine("\\[${problemLatex(response, method)}\\]")
            appendLine()
            appendLine("\\textbf{${LatexDisplayFormatter.escape(strings.answerLabel)}:} ${answerLatex(method)}")
            if (method.domain.isNotBlank()) {
                appendLine("\\\\ ${LatexDisplayFormatter.escape(strings.domainLabel)}: ${LatexDisplayFormatter.escape(method.domain)}")
            }
            if (method.steps.isNotEmpty()) {
                appendLine()
                appendLine("\\begin{enumerate}")
                method.steps.forEach { step ->
                    val transition = if (isTransition(step)) {
                        " \\[${stepSideLatex(step.beforeDisplay, step.before)} \\rightarrow ${stepSideLatex(step.afterDisplay, step.after)}\\]"
                    } else {
                        ""
                    }
                    appendLine("\\item ${LatexDisplayFormatter.escape(step.text)}$transition")
                }
                appendLine("\\end{enumerate}")
            }
        }.trim()
    }

    fun displayNodeToLatex(node: DisplayNodeDto): String = LatexDisplayFormatter.node(node)

    fun spansToLatex(spans: List<TextSpanDto>): String = LatexDisplayFormatter.spans(spans)

    private fun answerLatex(method: ExportMethod): String = when {
        method.answerSpans.isNotEmpty() -> LatexDisplayFormatter.spans(method.answerSpans)
        else -> LatexDisplayFormatter.escape(method.answer)
    }

    private fun problemLatex(response: SolveResponse, method: ExportMethod): String =
        method.steps.firstOrNull()?.beforeDisplay?.let(LatexDisplayFormatter::node)
            ?: response.problem

    private fun stepSideLatex(display: DisplayNodeDto?, fallback: String): String =
        display?.let(LatexDisplayFormatter::node) ?: fallback

    private fun unicodeStep(step: StepCardDto): String =
        if (isTransition(step)) "${step.before} → ${step.after}" else step.text

    private fun isTransition(step: StepCardDto): Boolean =
        step.kind != "conclusion" && (
            (step.beforeDisplay != null && step.afterDisplay != null && step.beforeDisplay != step.afterDisplay) ||
                (step.before.isNotBlank() && step.after.isNotBlank() && step.before != step.after)
            )

    private fun StringBuilder.appendMathBlock(latex: String) {
        appendLine("$$")
        appendLine(latex)
        appendLine("$$")
        appendLine()
    }

    private fun verificationBadge(method: ExportMethod, strings: UiStrings): String =
        method.confidenceLabel.ifBlank {
            when {
                !method.verified -> ""
                method.confidence == "numeric" -> strings.verifiedNumeric
                else -> strings.verifiedProved
            }
        }

    private data class ExportMethod(
        val label: String,
        val answer: String,
        val answerSpans: List<TextSpanDto>,
        val alternativeForms: List<String>,
        val domain: String,
        val confidence: String,
        val confidenceLabel: String,
        val verified: Boolean,
        val steps: List<StepCardDto>,
    )

    private fun methodOf(response: SolveResponse, methodIndex: Int): ExportMethod {
        val alternative = response.alternatives.getOrNull(methodIndex - 1)
        if (methodIndex > 0 && alternative != null) {
            return ExportMethod(
                label = alternative.methodLabel.ifBlank { alternative.methodId },
                answer = alternative.answer,
                answerSpans = alternative.answerSpans,
                alternativeForms = alternative.alternativeForms,
                domain = alternative.domain.ifBlank { response.domain },
                confidence = alternative.confidence,
                confidenceLabel = alternative.confidenceLabel,
                verified = alternative.verified,
                steps = alternative.steps,
            )
        }
        return ExportMethod(
            label = response.methodLabel.ifBlank { response.methodId },
            answer = response.answer,
            answerSpans = response.answerSpans,
            alternativeForms = response.alternativeForms,
            domain = response.domain,
            confidence = response.confidence,
            confidenceLabel = response.confidenceLabel,
            verified = response.verified,
            steps = response.steps,
        )
    }
}
