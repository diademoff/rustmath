package org.rustmath.ui.math

import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.Spacer
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.width
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.text.font.FontFamily
import androidx.compose.ui.unit.dp
import androidx.compose.ui.unit.sp
import org.rustmath.model.BinomKindDto
import org.rustmath.model.DisplayNodeDto
import org.rustmath.model.DisplayNodeKindDto
import org.rustmath.model.EndpointDto
import org.rustmath.model.LimitDirDto
import org.rustmath.model.LocaleDto
import org.rustmath.model.StackDelimDto

/** Builtin names are localized only for order-zero calls, so `y'(0)` keeps its prime. */
internal fun displayFuncLabel(name: String, order: Int, locale: LocaleDto): FuncHeadDisplay =
    if (order == 0) MathNotation.displayFuncHead(name, locale) else FuncHeadDisplay(name + "'".repeat(order.coerceAtLeast(1)))

private fun scriptContent(node: DisplayNodeDto?, text: String?, style: DisplayStyle): (@Composable () -> Unit)? =
    when {
        node != null -> { { DisplayNodeView(node, style) } }
        text != null -> { { DisplayText(text, style) } }
        else -> null
    }

@Composable
private fun BoundsColumn(upper: DisplayNodeDto?, lower: DisplayNodeDto?, style: DisplayStyle) {
    Column(verticalArrangement = Arrangement.Center) {
        if (upper != null) {
            Box(modifier = Modifier.padding(bottom = 2.dp)) { DisplayNodeView(upper, style) }
        }
        if (lower != null) DisplayNodeView(lower, style)
    }
}

@Composable
internal fun DisplayFuncView(kind: DisplayNodeKindDto.Func, style: DisplayStyle) {
    val label = displayFuncLabel(kind.name, kind.order, style.locale)
    val script = style.script
    MathAxisRowLayout {
        HeadWithSubscriptLayout(
            baseText = label.base,
            fontSize = style.fontSize,
            subSize = script.fontSize,
            textColor = style.textColor,
            subscriptContent = scriptContent(kind.base, label.subscript, script),
            superscriptContent = scriptContent(kind.exp, label.superscript, script),
        )
        if (kind.args.isNotEmpty()) {
            DelimitedBox(strokeColor = style.textColor, isAbs = false) {
                MathAxisRowLayout {
                    kind.args.forEachIndexed { index, arg ->
                        if (index > 0) DisplayText(", ", style)
                        DisplayNodeView(arg, style)
                    }
                }
            }
        }
    }
}

@Composable
internal fun DisplayDerivView(kind: DisplayNodeKindDto.Deriv, style: DisplayStyle) {
    val d = style.nestedFraction
    val order = if (kind.order > 1) kind.order.toString() else ""
    MathAxisRowLayout {
        FractionAxisLayout(
            barColor = style.textColor,
            vGapDp = 1.5.dp,
            hPadDp = 2.5.dp,
            barHeightDp = 1.1.dp,
            nodeTag = "display_deriv",
            numerator = {
                ScriptAttachLayout(
                    superscript = if (order.isNotEmpty()) { { DisplayText(order, style.script) } } else null,
                ) {
                    DisplayText("d", d)
                }
            },
            denominator = {
                MathAxisRowLayout {
                    DisplayText("d", d)
                    ScriptAttachLayout(
                        superscript = if (order.isNotEmpty()) { { DisplayText(order, style.script) } } else null,
                    ) {
                        DisplayText(kind.variable ?: "x", d, italic = true)
                    }
                }
            },
        )
        DisplayNodeView(kind.body, style)
    }
}

@Composable
internal fun DisplayPrimeView(kind: DisplayNodeKindDto.Prime, style: DisplayStyle) {
    ScriptAttachLayout(
        superscript = { DisplayText("'".repeat(kind.order.coerceAtLeast(1)), style.script) },
    ) {
        DisplayNodeView(kind.base, style)
    }
}

@Composable
internal fun DisplayLimitView(kind: DisplayNodeKindDto.Limit, style: DisplayStyle) {
    val limStyle = DisplayStyle((style.fontSize.value * 0.92f).coerceAtLeast(12f).sp, style.textColor, style.locale, style.depth)
    val dirStyle = style.script.script
    MathAxisRowLayout {
        OperatorWithLimitsLayout(
            modifier = Modifier.padding(end = 3.dp),
            lower = {
                MathAxisRowLayout {
                    kind.variable?.let {
                        DisplayText(it, style.script, italic = true)
                        DisplayText("→", style.script)
                    }
                    ScriptAttachLayout(
                        superscript = when (kind.dir) {
                            LimitDirDto.LEFT -> { { DisplayText("−", dirStyle) } }
                            LimitDirDto.RIGHT -> { { DisplayText("+", dirStyle) } }
                            LimitDirDto.BOTH -> null
                        },
                    ) {
                        DisplayNodeView(kind.point, style.script)
                    }
                }
            },
        ) {
            DisplayText("lim", limStyle)
        }
        DisplayNodeView(kind.body, style)
    }
}

@Composable
internal fun DisplayIntegralView(kind: DisplayNodeKindDto.Integral, style: DisplayStyle) {
    val scale = (style.fontSize.value / 24f).coerceIn(0.65f, 1.5f)
    val intHeightDp = (style.fontSize.value * 1.75f).coerceAtLeast(28f).dp
    MathAxisRowLayout {
        TexIntegralGlyph(color = style.textColor, heightDp = intHeightDp, scale = scale)
        if (kind.upper != null || kind.lower != null) {
            Box(modifier = Modifier.padding(end = 2.dp)) {
                BoundsColumn(kind.upper, kind.lower, style.script)
            }
        }
        DisplayNodeView(kind.body, style)
        kind.variable?.let {
            Spacer(Modifier.width(4.dp))
            DisplayText("d", style)
            DisplayText(it, style, italic = true)
        }
    }
}

@Composable
internal fun DisplayEvalBarView(kind: DisplayNodeKindDto.EvalBar, style: DisplayStyle) {
    EvalBarAxisLayout(
        barColor = style.textColor,
        upper = { DisplayNodeView(kind.upper, style.script) },
        lower = { DisplayNodeView(kind.lower, style.script) },
    ) {
        DisplayNodeView(kind.body, style)
    }
}

@Composable
internal fun DisplaySigmaView(kind: DisplayNodeKindDto.Sigma, style: DisplayStyle) {
    val sigma = DisplayStyle((style.fontSize.value * 1.40f).sp, style.textColor, style.locale, style.depth)
    MathAxisRowLayout {
        OperatorWithLimitsLayout(
            modifier = Modifier.padding(end = 4.dp),
            upper = { DisplayNodeView(kind.upper, style.script) },
            lower = {
                MathAxisRowLayout {
                    DisplayText(kind.variable, style.script, italic = true)
                    DisplayText("=", style.script)
                    DisplayNodeView(kind.lower, style.script)
                }
            },
        ) {
            DisplayText("Σ", sigma)
        }
        DisplayNodeView(kind.body, style)
    }
}

@Composable
internal fun DisplayMatrixView(kind: DisplayNodeKindDto.Matrix, style: DisplayStyle) {
    val rowCount = kind.rows.size
    val colCount = kind.rows.maxOfOrNull { it.size } ?: 0
    if (rowCount == 0 || colCount == 0) {
        DisplayText("[]", style)
        return
    }
    MatrixDelimitedGrid(rowCount, colCount, kind.delim, kind.augmentedCol, style.textColor) {
        for (r in 0 until rowCount) {
            for (c in 0 until colCount) {
                val cell = kind.rows[r].getOrNull(c)
                if (cell != null) DisplayNodeView(cell, style) else Spacer(Modifier)
            }
        }
    }
}

@Composable
internal fun DisplayStackView(kind: DisplayNodeKindDto.Stack, style: DisplayStyle) {
    if (kind.delim == StackDelimDto.BRACKET && style.locale == LocaleDto.EN) {
        MathAxisRowLayout {
            kind.rows.forEachIndexed { index, row ->
                if (index > 0) DisplayText("  or  ", style)
                DisplayNodeView(row, style)
            }
        }
        return
    }
    SystemDelimitedStack(delim = kind.delim, strokeColor = style.textColor) {
        Column(verticalArrangement = Arrangement.spacedBy(6.dp)) {
            kind.rows.forEach { DisplayNodeView(it, style) }
        }
    }
}

@Composable
internal fun DisplayIntervalSetView(kind: DisplayNodeKindDto.IntervalSet, style: DisplayStyle) {
    MathAxisRowLayout {
        kind.items.forEachIndexed { index, item ->
            if (index > 0) DisplayText(" ∪ ", style)
            DisplayEndpointView(item.lower, isUpper = false, style)
            DisplayText(", ", style)
            DisplayEndpointView(item.upper, isUpper = true, style)
        }
    }
}

@Composable
private fun DisplayEndpointView(endpoint: EndpointDto, isUpper: Boolean, style: DisplayStyle) {
    when (endpoint) {
        is EndpointDto.Finite -> {
            if (!isUpper) DisplayText(if (endpoint.inclusive) "[" else "(", style)
            DisplayNodeView(endpoint.value, style)
            if (isUpper) DisplayText(if (endpoint.inclusive) "]" else ")", style)
        }

        EndpointDto.NegInf -> DisplayText(if (isUpper) "−∞)" else "(−∞", style)
        EndpointDto.PosInf -> DisplayText(if (isUpper) "+∞)" else "(+∞", style)
    }
}

@Composable
internal fun DisplayBinomView(kind: DisplayNodeKindDto.Binom, style: DisplayStyle) {
    val letter = when (kind.kind) {
        BinomKindDto.CHOOSE -> "C"
        BinomKindDto.PERM -> if (style.locale == LocaleDto.RU) "A" else "P"
    }
    MathAxisRowLayout {
        if (style.locale == LocaleDto.RU) {
            ScriptAttachLayout(
                superscript = { DisplayNodeView(kind.r, style.script) },
                subscript = { DisplayNodeView(kind.n, style.script) },
            ) {
                DisplayText(letter, style)
            }
        } else {
            val offset = Modifier.padding(top = (style.fontSize.value * 0.32f).dp)
            Box(modifier = offset) { DisplayNodeView(kind.n, style.script) }
            ScriptAttachLayout(subscript = { DisplayNodeView(kind.r, style.script) }) {
                DisplayText(letter, style)
            }
        }
    }
}
