package org.rustmath.ui.components

import androidx.compose.material3.MaterialTheme
import androidx.compose.runtime.Composable
import org.rustmath.model.TextSpanDto
import org.rustmath.ui.i18n.UiStrings
import org.rustmath.ui.math.TextSpansView
import org.rustmath.ui.theme.MathTextSize

@Composable
internal fun DomainLine(domain: String, spans: List<TextSpanDto>, strings: UiStrings) {
    if (spans.isEmpty() && domain.isBlank()) return
    val prefix = strings.labelPrefix(strings.domainLabel)
    TextSpansView(
        spans = if (spans.isEmpty()) listOf(TextSpanDto.Text("$prefix\u2066$domain\u2069"))
            else listOf(TextSpanDto.Text(prefix)) + spans,
        textStyle = MaterialTheme.typography.bodyMedium,
        mathFontSize = MathTextSize.Detail,
        textColor = MaterialTheme.colorScheme.onSurfaceVariant,
        showDiffHighlights = false,
    )
}
