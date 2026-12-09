package org.rustmath.ui.math

import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.ExperimentalLayoutApi
import androidx.compose.foundation.layout.FlowRow
import androidx.compose.foundation.layout.padding
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.text.TextStyle
import androidx.compose.ui.text.font.FontWeight
import androidx.compose.ui.unit.TextUnit
import androidx.compose.ui.unit.dp
import org.rustmath.model.TextSpanDto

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
) {
    val hasInlineMath = spans.size > 1 && spans.any { it is TextSpanDto.Math }
    FlowRow(
        modifier = modifier,
        horizontalArrangement = Arrangement.Start,
        verticalArrangement = Arrangement.spacedBy(2.dp),
        itemVerticalAlignment = Alignment.CenterVertically,
    ) {
        spans.forEach { span ->
            when (span) {
                is TextSpanDto.Text -> {
                    val chunks = if (hasInlineMath && span.text.length > 16 && span.text.contains(' ')) {
                        splitProseWords(span.text)
                    } else {
                        listOf(span.text)
                    }
                    chunks.forEach { chunk ->
                        Text(
                            text = chunk,
                            style = textStyle,
                            color = textColor,
                        )
                    }
                }

                is TextSpanDto.Math -> DisplayFormulaView(
                    node = span.display,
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
