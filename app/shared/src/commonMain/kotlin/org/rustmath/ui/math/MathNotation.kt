package org.rustmath.ui.math

import androidx.compose.runtime.compositionLocalOf
import org.rustmath.model.LocaleDto

/**
 * Active mathematical notation locale (`RU` displays `tg`, `ctg`, `arcsin`, `arccos`, `arctg`,
 * `arcctg`, `lg`, `:` here and `Cₙᵏ`/`Aₙᵏ` in `BinomNodeView`; `EN` displays `tan`, `cot`,
 * `sin⁻¹`..`cot⁻¹`, `log₁₀`, `÷` here and `ₙCₖ`/`ₙPₖ` in `BinomNodeView`).
 * Canonical protocol serialization is always locale-independent.
 */
val LocalFormulaLocale = compositionLocalOf { LocaleDto.RU }

data class FuncHeadDisplay(
    val base: String,
    val subscript: String? = null,
    val superscript: String? = null,
)

object MathNotation {
    fun displayFuncHead(name: String, locale: LocaleDto): FuncHeadDisplay {
        val ru = locale == LocaleDto.RU
        return when (name) {
            "tan" -> FuncHeadDisplay(if (ru) "tg" else "tan")
            "cot" -> FuncHeadDisplay(if (ru) "ctg" else "cot")
            "asin" -> if (ru) FuncHeadDisplay("arcsin") else FuncHeadDisplay("sin", superscript = "−1")
            "acos" -> if (ru) FuncHeadDisplay("arccos") else FuncHeadDisplay("cos", superscript = "−1")
            "atan" -> if (ru) FuncHeadDisplay("arctg") else FuncHeadDisplay("tan", superscript = "−1")
            "acot" -> if (ru) FuncHeadDisplay("arcctg") else FuncHeadDisplay("cot", superscript = "−1")
            "asec" -> if (ru) FuncHeadDisplay("arcsec") else FuncHeadDisplay("sec", superscript = "−1")
            "acsc" -> if (ru) FuncHeadDisplay("arccsc") else FuncHeadDisplay("csc", superscript = "−1")
            "log10" -> if (ru) FuncHeadDisplay("lg") else FuncHeadDisplay("log", subscript = "10")
            "re", "real" -> FuncHeadDisplay("Re")
            "im", "imag" -> FuncHeadDisplay("Im")
            else -> FuncHeadDisplay(name)
        }
    }

    fun displayOperator(text: String, locale: LocaleDto): String =
        if (locale == LocaleDto.RU && text == "÷") ":" else text
}
