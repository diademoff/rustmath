package org.rustmath.ui.math

import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.ExperimentalLayoutApi
import androidx.compose.foundation.layout.FlowRow
import androidx.compose.foundation.layout.Row
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.rememberScrollState
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.text.TextStyle
import androidx.compose.ui.text.font.FontWeight
import androidx.compose.ui.unit.TextUnit
import androidx.compose.ui.unit.dp
import org.rustmath.model.DisplayNodeKindDto
import org.rustmath.model.TextSpanDto
import org.rustmath.ui.MathLayout
import org.rustmath.ui.scrollableMath

/**
 * Wraps localized prose and inline 2D math into one flow layout so mixed sentences with
 * fractions, powers, radicals, and intervals wrap smoothly word-by-word without truncating.
 */
@OptIn(ExperimentalLayoutApi::class)
@Composable
fun TextSpansView(
    spans: List<TextSpanDto>,
    textStyle: TextStyle,
    mathFontSize: TextUnit,
    textColor: Color,
    modifier: Modifier = Modifier,
    mathFontWeight: FontWeight = FontWeight.Normal,
    showDiffHighlights: Boolean = true,
    scrollMath: Boolean = true,
) {
    val clauses = splitSemicolonClauses(spans)
    if (clauses.size > 1) {
        Column(modifier = modifier, verticalArrangement = Arrangement.spacedBy(4.dp)) {
            clauses.forEach { clause ->
                TextSpansLine(
                    spans = clause,
                    textStyle = textStyle,
                    mathFontSize = mathFontSize,
                    textColor = textColor,
                    mathFontWeight = mathFontWeight,
                    showDiffHighlights = showDiffHighlights,
                    scrollMath = scrollMath,
                )
            }
        }
    } else {
        TextSpansLine(
            spans = spans,
            textStyle = textStyle,
            mathFontSize = mathFontSize,
            textColor = textColor,
            modifier = modifier,
            mathFontWeight = mathFontWeight,
            showDiffHighlights = showDiffHighlights,
            scrollMath = scrollMath,
        )
    }
}

@OptIn(ExperimentalLayoutApi::class)
@Composable
private fun TextSpansLine(
    spans: List<TextSpanDto>,
    textStyle: TextStyle,
    mathFontSize: TextUnit,
    textColor: Color,
    modifier: Modifier = Modifier,
    mathFontWeight: FontWeight = FontWeight.Normal,
    showDiffHighlights: Boolean = true,
    scrollMath: Boolean = true,
) {
    val hasInlineMath = spans.size > 1 && spans.any { it is TextSpanDto.Math }
    FlowRow(
        modifier = modifier,
        horizontalArrangement = Arrangement.Start,
        verticalArrangement = Arrangement.spacedBy(2.dp),
        itemVerticalAlignment = Alignment.CenterVertically,
    ) {
        var index = 0
        while (index < spans.size) {
            val start = index
            val end = spans.mathRunEnd(start)
            if (end > start) {
                MathLayout {
                    Row(
                        modifier = if (scrollMath) Modifier.scrollableMath(rememberScrollState()) else Modifier,
                        verticalAlignment = Alignment.CenterVertically,
                    ) {
                        for (i in start until end) {
                            when (val part = spans[i]) {
                                is TextSpanDto.Text -> Text(part.text, style = textStyle, color = textColor)
                                is TextSpanDto.Math -> DisplayFormulaView(
                                    node = part.display,
                                    fontSize = mathFontSize,
                                    textColor = textColor,
                                    fontWeight = mathFontWeight,
                                    showDiffHighlights = showDiffHighlights,
                                    modifier = Modifier.padding(horizontal = 2.dp),
                                )
                            }
                        }
                    }
                }
                index = end
            } else {
                val text = (spans[start] as TextSpanDto.Text).text
                val chunks = if (hasInlineMath && text.length > 16 && text.contains(' ')) {
                    splitProseWords(text)
                } else {
                    listOf(text)
                }
                chunks.forEach { chunk -> Text(chunk, style = textStyle, color = textColor) }
                index++
            }
        }
    }
}

private val INLINE_MATH_CONNECTORS = setOf("←", "↔", "→", "⇒", "⇔", ":", ",", "=", "≠", "≈", "<", ">", "≤", "≥")
private val ASCII_LHS_ASSIGN = Regex("^[;\\s]*[A-Za-z][A-Za-z0-9_()]*\\s*=$")

// Put multi-clause `; `-separated branches, row-ops, and eigenpairs on stacked lines.
internal fun splitSemicolonClauses(spans: List<TextSpanDto>): List<List<TextSpanDto>> {
    if (spans.size < 7 || spans.none { it == TextSpanDto.Text("; ") }) return listOf(spans)
    val out = mutableListOf<List<TextSpanDto>>()
    var current = mutableListOf<TextSpanDto>()
    for (span in spans) {
        if (span == TextSpanDto.Text("; ") && current.isNotEmpty()) {
            out.add(current)
            current = mutableListOf()
        } else {
            current.add(span)
        }
    }
    if (current.isNotEmpty()) out.add(current)
    return if (out.size > 1) out else listOf(spans)
}

// Keep coordinates, `f(0) = value`, and adjacent arrow/relation math connectors inside one LTR run.
internal fun List<TextSpanDto>.mathRunEnd(start: Int): Int {
    if (this[start] == TextSpanDto.Text("(") && getOrNull(start + 1) is TextSpanDto.Math &&
        (getOrNull(start + 2) as? TextSpanDto.Text)?.text?.trim() == "," &&
        getOrNull(start + 3) is TextSpanDto.Math && getOrNull(start + 4) == TextSpanDto.Text(")")
    ) return start + 5
    var end = when (val first = getOrNull(start)) {
        is TextSpanDto.Math -> start + 1
        is TextSpanDto.Text -> if (ASCII_LHS_ASSIGN.matches(first.text.trim()) && getOrNull(start + 1) is TextSpanDto.Math) {
            start + 2
        } else {
            return start
        }
        null -> return start
    }
    while (end < size) {
        when (val current = this[end]) {
            is TextSpanDto.Math -> end++
            is TextSpanDto.Text -> {
                // A comma following a complete equation is a safe wrap point (e.g. before k ∈ ℤ).
                // Coordinate tuples and intervals retain their original LTR grouping.
                if (current.text.trim() == "," && (this[start] as? TextSpanDto.Math)?.display?.node is DisplayNodeKindDto.Rel) {
                    return end + 1
                }
                if (current.text.trim() in INLINE_MATH_CONNECTORS && getOrNull(end + 1) is TextSpanDto.Math) {
                    end += 2
                } else {
                    break
                }
            }
        }
    }
    return end
}

private fun splitProseWords(text: String): List<String> {
    val result = mutableListOf<String>()
    var start = 0
    val len = text.length
    while (start < len) {
        var end = start
        while (end < len && text[end] == ' ') end++
        while (end < len && text[end] != ' ') end++
        while (end < len && text[end] == ' ') end++
        if (end > start) {
            result.add(text.substring(start, end))
        }
        start = end
    }
    return result
}
