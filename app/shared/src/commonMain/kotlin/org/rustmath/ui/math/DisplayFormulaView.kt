package org.rustmath.ui.math

import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.padding
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.ui.Modifier
import androidx.compose.ui.draw.drawBehind
import androidx.compose.ui.draw.drawWithContent
import androidx.compose.ui.geometry.CornerRadius
import androidx.compose.ui.geometry.Offset
import androidx.compose.ui.geometry.Size
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.text.font.FontStyle
import androidx.compose.ui.unit.TextUnit
import androidx.compose.ui.unit.dp
import androidx.compose.ui.unit.sp
import org.rustmath.model.DelimKindDto
import org.rustmath.model.DiffRoleDto
import org.rustmath.model.DisplayNodeDto
import org.rustmath.model.DisplayNodeKindDto
import org.rustmath.model.LocaleDto
import org.rustmath.model.RelOpDto
import org.rustmath.model.UnaryOpDto

internal fun TextUnit.displayLineHeight(): TextUnit = (value * 1.25f).sp

internal fun TextUnit.displayScriptSize(): TextUnit = (value * 0.7f).coerceAtLeast(9f).sp

/** Font, color, and locale threaded through the read-only renderer. */
internal data class DisplayStyle(
    val fontSize: TextUnit,
    val textColor: Color,
    val locale: LocaleDto,
) {
    /** Script-sized style for sub/superscripts and limits. */
    val script: DisplayStyle get() = copy(fontSize = fontSize.displayScriptSize())
}

/** Single-line math text with the shared line height used by every read-only construct. */
@Composable
internal fun DisplayText(
    text: String,
    fontSize: TextUnit,
    color: Color,
    modifier: Modifier = Modifier,
    italic: Boolean = false,
) {
    Text(
        text = text,
        color = color,
        fontSize = fontSize,
        lineHeight = fontSize.displayLineHeight(),
        modifier = modifier,
        fontStyle = if (italic) FontStyle.Italic else FontStyle.Normal,
    )
}

@Composable
internal fun DisplayText(
    text: String,
    style: DisplayStyle,
    modifier: Modifier = Modifier,
    italic: Boolean = false,
) {
    DisplayText(text, style.fontSize, style.textColor, modifier, italic)
}

/**
 * Read-only renderer for a [DisplayNodeDto] tree. Applies the optional [DiffRoleDto] tint and
 * dispatches every node kind; calculus and aggregate constructs live in `DisplayFormulaCompoundView`.
 */
@Composable
fun DisplayFormulaView(
    node: DisplayNodeDto,
    fontSize: TextUnit,
    textColor: Color,
    modifier: Modifier = Modifier,
    locale: LocaleDto = LocalFormulaLocale.current,
) {
    Box(modifier = modifier) {
        DisplayNodeView(node, DisplayStyle(fontSize, textColor, locale))
    }
}

@Composable
internal fun DisplayNodeView(node: DisplayNodeDto, style: DisplayStyle) {
    val tint = node.diff.tintColor()
    if (tint == null) {
        DisplayNodeKindView(node.node, style)
        return
    }
    val cancelled = node.diff == DiffRoleDto.CANCELLED
    val strikeColor = if (cancelled) MaterialTheme.colorScheme.error else Color.Unspecified
    Box(
        modifier = Modifier.drawWithContent {
            drawRoundRect(
                color = tint.copy(alpha = 0.45f),
                topLeft = Offset(-2.dp.toPx(), 0f),
                size = Size(size.width + 4.dp.toPx(), size.height),
                cornerRadius = CornerRadius(4.dp.toPx()),
            )
            drawContent()
            if (cancelled) {
                drawLine(
                    color = strikeColor,
                    start = Offset(0f, size.height),
                    end = Offset(size.width, 0f),
                    strokeWidth = 1.6.dp.toPx(),
                )
            }
        },
    ) {
        DisplayNodeKindView(node.node, style)
    }
}

@Composable
private fun DisplayNodeKindView(kind: DisplayNodeKindDto, style: DisplayStyle) {
    when (kind) {
        is DisplayNodeKindDto.Atom -> DisplayText(kind.text, style)

        is DisplayNodeKindDto.Sub -> MathAxisRowLayout {
            DisplayNodeView(kind.base, style)
            Box(modifier = Modifier.padding(top = (style.fontSize.value * 0.30f).dp)) {
                DisplayNodeView(kind.index, style.script)
            }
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
                    DisplayText(" · ", style)
                }
                DisplayNodeView(factor, style)
            }
        }

        is DisplayNodeKindDto.Frac -> FractionAxisLayout(
            barColor = style.textColor,
            vGapDp = 2.dp,
            hPadDp = 3.dp,
            barHeightDp = 1.3.dp,
            nodeTag = "display_frac",
            numerator = { DisplayNodeView(kind.num, style) },
            denominator = { DisplayNodeView(kind.den, style) },
        )

        is DisplayNodeKindDto.Pow -> MathAxisRowLayout {
            DisplayNodeView(kind.base, style)
            Box(modifier = Modifier.padding(bottom = (style.fontSize.value * 0.3f).dp)) {
                DisplayNodeView(kind.exp, style.script)
            }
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
        is DisplayNodeKindDto.Frac, is DisplayNodeKindDto.Unary,
        is DisplayNodeKindDto.Binom, is DisplayNodeKindDto.Matrix -> true
        else -> false
    }
    return nextIsNum || prev is DisplayNodeKindDto.Frac || prev is DisplayNodeKindDto.Matrix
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
private fun DiffRoleDto?.tintColor(): Color? = when (this) {
    DiffRoleDto.ADDED -> MaterialTheme.colorScheme.primaryContainer
    DiffRoleDto.REMOVED -> MaterialTheme.colorScheme.errorContainer
    DiffRoleDto.CHANGED -> MaterialTheme.colorScheme.secondaryContainer
    DiffRoleDto.SUBSTITUTED -> MaterialTheme.colorScheme.tertiaryContainer
    DiffRoleDto.CANCELLED -> MaterialTheme.colorScheme.errorContainer
    DiffRoleDto.CONTEXT, null -> null
}
