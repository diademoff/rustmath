package org.rustmath.ui.math

import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.padding
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.runtime.CompositionLocalProvider
import androidx.compose.ui.Modifier
import androidx.compose.ui.draw.drawBehind
import androidx.compose.ui.draw.drawWithContent
import androidx.compose.ui.geometry.CornerRadius
import androidx.compose.ui.geometry.Offset
import androidx.compose.ui.geometry.Size
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.text.font.FontStyle
import androidx.compose.ui.text.font.FontWeight
import androidx.compose.ui.unit.TextUnit
import androidx.compose.ui.unit.dp
import androidx.compose.ui.unit.sp
import org.rustmath.model.AtomKindDto
import org.rustmath.model.DelimKindDto
import org.rustmath.model.DiffRoleDto
import org.rustmath.model.DisplayNodeDto
import org.rustmath.model.DisplayNodeKindDto
import org.rustmath.model.LocaleDto
import org.rustmath.model.RelOpDto
import org.rustmath.model.UnaryOpDto

internal fun TextUnit.displayLineHeight(): TextUnit = (value * 1.18f).sp

internal fun TextUnit.displayScriptSize(): TextUnit = (value * 0.70f).coerceAtLeast(9f).sp

/** Font, color, depth, weight, diff mode, and locale threaded through the read-only renderer. */
internal data class DisplayStyle(
    val fontSize: TextUnit,
    val textColor: Color,
    val locale: LocaleDto,
    val depth: Int = 0,
    val fontWeight: FontWeight = FontWeight.Normal,
    val showDiffHighlights: Boolean = true,
) {
    /** Script-sized style for sub/superscripts and limits. */
    val script: DisplayStyle get() = copy(fontSize = fontSize.displayScriptSize(), depth = depth + 1)

    /** Fraction-scaled style shrinking nested numerators/denominators cleanly like TeX. */
    val nestedFraction: DisplayStyle
        get() {
            val scale = if (depth == 0) 0.88f else 0.84f
            return copy(fontSize = (fontSize.value * scale).coerceAtLeast(10f).sp, depth = depth + 1)
        }
}

/** Single-line math text rendered with the bundled TeX font set. */
@Composable
internal fun DisplayText(
    text: String,
    fontSize: TextUnit,
    color: Color,
    modifier: Modifier = Modifier,
    italic: Boolean = false,
    fontWeight: FontWeight = FontWeight.Normal,
) {
    val fonts = LocalMathFonts.current
    val normalized = MathTypography.normalizeOperatorGlyph(text)
    Text(
        text = normalized,
        color = color,
        fontSize = fontSize,
        lineHeight = fontSize.displayLineHeight(),
        modifier = modifier,
        fontFamily = if (italic) fonts.mathItalic else fonts.roman,
        fontStyle = if (italic) FontStyle.Italic else FontStyle.Normal,
        fontWeight = fontWeight,
    )
}

@Composable
internal fun DisplayText(
    text: String,
    style: DisplayStyle,
    modifier: Modifier = Modifier,
    italic: Boolean = false,
) {
    DisplayText(text, style.fontSize, style.textColor, modifier, italic, style.fontWeight)
}

/**
 * Read-only renderer for a [DisplayNodeDto] tree. Applies the optional [DiffRoleDto] semantic
 * Material 3 ink/wash styling when [showDiffHighlights] is enabled.
 */
@Composable
fun DisplayFormulaView(
    node: DisplayNodeDto,
    fontSize: TextUnit,
    textColor: Color,
    modifier: Modifier = Modifier,
    locale: LocaleDto = LocalFormulaLocale.current,
    fontWeight: FontWeight = FontWeight.Normal,
    showDiffHighlights: Boolean = true,
) {
    val mathFonts = rememberMathFontSet()
    CompositionLocalProvider(LocalMathFonts provides mathFonts) {
        Box(modifier = modifier) {
            DisplayNodeView(
                node,
                DisplayStyle(
                    fontSize = fontSize,
                    textColor = textColor,
                    locale = locale,
                    fontWeight = fontWeight,
                    showDiffHighlights = showDiffHighlights,
                ),
            )
        }
    }
}

private data class DiffVisualStyle(
    val inkColor: Color,
    val washColor: Color,
    val struck: Boolean = false,
)

@Composable
internal fun DisplayNodeView(node: DisplayNodeDto, style: DisplayStyle) {
    val visual = if (style.showDiffHighlights) node.diff.semanticVisual() else null
    if (visual == null) {
        DisplayNodeKindView(node.node, style)
        return
    }
    val tintedStyle = style.copy(textColor = visual.inkColor)
    Box(
        modifier = Modifier.drawWithContent {
            drawRoundRect(
                color = visual.washColor,
                topLeft = Offset(-2.dp.toPx(), 0f),
                size = Size(size.width + 4.dp.toPx(), size.height),
                cornerRadius = CornerRadius(5.dp.toPx()),
            )
            drawContent()
            if (visual.struck) {
                drawLine(
                    color = visual.inkColor,
                    start = Offset(0f, size.height),
                    end = Offset(size.width, 0f),
                    strokeWidth = 1.6.dp.toPx(),
                )
            }
        },
    ) {
        DisplayNodeKindView(node.node, tintedStyle)
    }
}

@Composable
private fun DisplayNodeKindView(kind: DisplayNodeKindDto, style: DisplayStyle) {
    when (kind) {
        is DisplayNodeKindDto.Atom -> {
            val glyph = when (kind.kind) {
                AtomKindDto.CONST -> MathTypography.displayConstantGlyph(kind.text)
                else -> kind.text
            }
            val italic = when (kind.kind) {
                AtomKindDto.SYMBOL -> MathTypography.isItalicSymbol(glyph)
                AtomKindDto.CONST -> MathTypography.isItalicConst(glyph)
                AtomKindDto.NUMBER -> false
            }
            DisplayText(glyph, style, italic = italic)
        }

        is DisplayNodeKindDto.Sub -> ScriptAttachLayout(
            subscript = { DisplayNodeView(kind.index, style.script) },
        ) {
            DisplayNodeView(kind.base, style)
        }

        is DisplayNodeKindDto.Unary -> DisplayUnaryView(kind, style)

        is DisplayNodeKindDto.PlusMinus -> MathAxisRowLayout {
            DisplayNodeView(kind.left, style)
            DisplayText(" ± ", style)
            DisplayNodeView(kind.right, style)
        }

        is DisplayNodeKindDto.Add -> DisplayAddView(kind, style)

        is DisplayNodeKindDto.Mul -> MathAxisRowLayout {
            kind.factors.forEachIndexed { index, factor ->
                if (index > 0 && needsMulDot(kind.factors[index - 1].node, factor.node)) {
                    DisplayText(" ⋅ ", style)
                }
                DisplayNodeView(factor, style)
            }
        }

        is DisplayNodeKindDto.Frac -> {
            val childStyle = style.nestedFraction
            FractionAxisLayout(
                barColor = style.textColor,
                vGapDp = 1.8.dp,
                hPadDp = 3.dp,
                barHeightDp = 1.15.dp,
                nodeTag = "display_frac",
                numerator = { DisplayNodeView(kind.num, childStyle) },
                denominator = { DisplayNodeView(kind.den, childStyle) },
            )
        }

        is DisplayNodeKindDto.Mixed -> {
            val childStyle = style.nestedFraction
            MathAxisRowLayout {
                DisplayNodeView(kind.whole, style)
                FractionAxisLayout(
                    barColor = style.textColor,
                    vGapDp = 1.6.dp,
                    hPadDp = 2.5.dp,
                    barHeightDp = 1.1.dp,
                    nodeTag = "display_mixed",
                    numerator = { DisplayNodeView(kind.num, childStyle) },
                    denominator = { DisplayNodeView(kind.den, childStyle) },
                )
            }
        }

        is DisplayNodeKindDto.Pow -> ScriptAttachLayout(
            superscript = { DisplayNodeView(kind.exp, style.script) },
        ) {
            DisplayNodeView(kind.base, style)
        }

        is DisplayNodeKindDto.Root -> RadicalAxisLayout(
            strokeColor = style.textColor,
            scale = (style.fontSize.value / 28f).coerceIn(0.7f, 1.6f),
            nodeTag = "display_root",
            onInspectBounds = null,
            degree = kind.degree?.let { degree -> { DisplayNodeView(degree, style.script) } },
            radicand = { DisplayNodeView(kind.radicand, style) },
        )

        is DisplayNodeKindDto.Delimited -> DelimitedBox(
            strokeColor = style.textColor,
            isAbs = kind.kind == DelimKindDto.ABS,
        ) {
            DisplayNodeView(kind.inner, style)
        }

        is DisplayNodeKindDto.Rel -> MathAxisRowLayout {
            DisplayNodeView(kind.left, style)
            DisplayText(" ${kind.op.symbol()} ", style)
            DisplayNodeView(kind.right, style)
        }

        is DisplayNodeKindDto.Func -> DisplayFuncView(kind, style)
        is DisplayNodeKindDto.Deriv -> DisplayDerivView(kind, style)
        is DisplayNodeKindDto.Prime -> DisplayPrimeView(kind, style)
        is DisplayNodeKindDto.Limit -> DisplayLimitView(kind, style)
        is DisplayNodeKindDto.Integral -> DisplayIntegralView(kind, style)
        is DisplayNodeKindDto.EvalBar -> DisplayEvalBarView(kind, style)
        is DisplayNodeKindDto.Sigma -> DisplaySigmaView(kind, style)
        is DisplayNodeKindDto.Matrix -> DisplayMatrixView(kind, style)
        is DisplayNodeKindDto.Stack -> DisplayStackView(kind, style)
        is DisplayNodeKindDto.IntervalSet -> DisplayIntervalSetView(kind, style)
        is DisplayNodeKindDto.Binom -> DisplayBinomView(kind, style)
    }
}

@Composable
private fun DisplayUnaryView(kind: DisplayNodeKindDto.Unary, style: DisplayStyle) {
    when (kind.op) {
        UnaryOpDto.NEG -> MathAxisRowLayout {
            DisplayText("−", style)
            DisplayNodeView(kind.arg, style)
        }

        UnaryOpDto.PLUS_MINUS -> MathAxisRowLayout {
            DisplayText("±", style)
            DisplayNodeView(kind.arg, style)
        }

        UnaryOpDto.FACTORIAL -> MathAxisRowLayout {
            DisplayNodeView(kind.arg, style)
            DisplayText("!", style)
        }

        UnaryOpDto.OVERLINE -> Box(
            modifier = Modifier
                .padding(top = 2.dp)
                .drawBehind {
                    val stroke = 1.2.dp.toPx()
                    drawLine(style.textColor, Offset(0f, stroke / 2f), Offset(size.width, stroke / 2f), stroke)
                },
        ) {
            DisplayNodeView(kind.arg, style)
        }

        UnaryOpDto.PERCENT -> MathAxisRowLayout {
            DisplayNodeView(kind.arg, style)
            DisplayText("%", style)
        }
    }
}

@Composable
private fun DisplayAddView(kind: DisplayNodeKindDto.Add, style: DisplayStyle) {
    MathAxisRowLayout {
        kind.terms.forEachIndexed { index, term ->
            val negated = if (index == 0) {
                null
            } else {
                (term.node as? DisplayNodeKindDto.Unary)?.takeIf { it.op == UnaryOpDto.NEG }
            }
            if (index > 0) DisplayText(if (negated != null) " − " else " + ", style)
            if (negated != null) {
                DisplayNodeView(negated.arg.copy(diff = term.diff ?: negated.arg.diff), style)
            } else {
                DisplayNodeView(term, style)
            }
        }
    }
}

private fun needsMulDot(prev: DisplayNodeKindDto, next: DisplayNodeKindDto): Boolean {
    val nextIsNum = when (next) {
        is DisplayNodeKindDto.Atom -> next.kind == org.rustmath.model.AtomKindDto.NUMBER
        is DisplayNodeKindDto.Pow -> (next.base.node as? DisplayNodeKindDto.Atom)?.kind == org.rustmath.model.AtomKindDto.NUMBER
        is DisplayNodeKindDto.Frac, is DisplayNodeKindDto.Mixed, is DisplayNodeKindDto.Unary,
        is DisplayNodeKindDto.Binom, is DisplayNodeKindDto.Matrix -> true
        else -> false
    }
    return nextIsNum || prev is DisplayNodeKindDto.Frac || prev is DisplayNodeKindDto.Mixed || prev is DisplayNodeKindDto.Matrix
}

private fun RelOpDto.symbol(): String = when (this) {
    RelOpDto.EQ -> "="
    RelOpDto.NEQ -> "≠"
    RelOpDto.LT -> "<"
    RelOpDto.LE -> "≤"
    RelOpDto.GT -> ">"
    RelOpDto.GE -> "≥"
}

@Composable
private fun DiffRoleDto?.semanticVisual(): DiffVisualStyle? {
    val scheme = MaterialTheme.colorScheme
    return when (this) {
        DiffRoleDto.ADDED -> DiffVisualStyle(scheme.primary, scheme.primaryContainer.copy(alpha = 0.24f))
        DiffRoleDto.CHANGED -> DiffVisualStyle(scheme.primary, scheme.secondaryContainer.copy(alpha = 0.30f))
        DiffRoleDto.SUBSTITUTED -> DiffVisualStyle(scheme.tertiary, scheme.tertiaryContainer.copy(alpha = 0.28f))
        DiffRoleDto.REMOVED -> DiffVisualStyle(scheme.error, scheme.errorContainer.copy(alpha = 0.26f))
        DiffRoleDto.CANCELLED -> DiffVisualStyle(scheme.error, scheme.errorContainer.copy(alpha = 0.26f), struck = true)
        DiffRoleDto.CONTEXT, null -> null
    }
}
