package org.rustmath.model

import kotlinx.serialization.SerialName
import kotlinx.serialization.Serializable
import kotlinx.serialization.json.Json
import kotlinx.serialization.json.JsonClassDiscriminator

@Serializable
enum class DiffRoleDto {
    @SerialName("added") ADDED,
    @SerialName("removed") REMOVED,
    @SerialName("changed") CHANGED,
    @SerialName("context") CONTEXT,
    @SerialName("substituted") SUBSTITUTED,
    @SerialName("cancelled") CANCELLED,
}

@Serializable
enum class AtomKindDto {
    @SerialName("number") NUMBER,
    @SerialName("symbol") SYMBOL,
    @SerialName("const") CONST,
}

@Serializable
enum class UnaryOpDto {
    @SerialName("neg") NEG,
    @SerialName("plus_minus") PLUS_MINUS,
    @SerialName("factorial") FACTORIAL,
    @SerialName("overline") OVERLINE,
    @SerialName("percent") PERCENT,
}

@Serializable
enum class DelimKindDto {
    @SerialName("paren") PAREN,
    @SerialName("abs") ABS,
}

@Serializable
enum class LimitDirDto {
    @SerialName("both") BOTH,
    @SerialName("left") LEFT,
    @SerialName("right") RIGHT,
}

@Serializable
enum class MatrixDelimDto {
    @SerialName("bracket") BRACKET,
    @SerialName("bar") BAR,
}

@Serializable
enum class StackDelimDto {
    @SerialName("brace") BRACE,
    @SerialName("bracket") BRACKET,
    @SerialName("none") NONE,
}

@Serializable
enum class BinomKindDto {
    @SerialName("choose") CHOOSE,
    @SerialName("perm") PERM,
}

@Serializable
enum class RelOpDto {
    @SerialName("eq") EQ,
    @SerialName("neq") NEQ,
    @SerialName("lt") LT,
    @SerialName("le") LE,
    @SerialName("gt") GT,
    @SerialName("ge") GE,
}

@Serializable
@JsonClassDiscriminator("k")
sealed interface EndpointDto {
    @Serializable @SerialName("finite")
    data class Finite(val value: DisplayNodeDto, val inclusive: Boolean) : EndpointDto

    @Serializable @SerialName("neg_inf")
    data object NegInf : EndpointDto

    @Serializable @SerialName("pos_inf")
    data object PosInf : EndpointDto
}

@Serializable
data class IntervalItemDto(val lower: EndpointDto, val upper: EndpointDto)

@Serializable
data class DisplayNodeDto(
    val node: DisplayNodeKindDto,
    val diff: DiffRoleDto? = null,
)

@Serializable
@JsonClassDiscriminator("k")
sealed interface DisplayNodeKindDto {
    @Serializable @SerialName("atom")
    data class Atom(val kind: AtomKindDto, val text: String) : DisplayNodeKindDto

    @Serializable @SerialName("sub")
    data class Sub(val base: DisplayNodeDto, val index: DisplayNodeDto) : DisplayNodeKindDto

    @Serializable @SerialName("unary")
    data class Unary(val op: UnaryOpDto, val arg: DisplayNodeDto) : DisplayNodeKindDto

    @Serializable @SerialName("plus_minus")
    data class PlusMinus(val left: DisplayNodeDto, val right: DisplayNodeDto) : DisplayNodeKindDto

    @Serializable @SerialName("add")
    data class Add(val terms: List<DisplayNodeDto>) : DisplayNodeKindDto

    @Serializable @SerialName("mul")
    data class Mul(val factors: List<DisplayNodeDto>) : DisplayNodeKindDto

    @Serializable @SerialName("frac")
    data class Frac(val num: DisplayNodeDto, val den: DisplayNodeDto) : DisplayNodeKindDto

    @Serializable @SerialName("mixed")
    data class Mixed(
        val whole: DisplayNodeDto,
        val num: DisplayNodeDto,
        val den: DisplayNodeDto,
    ) : DisplayNodeKindDto

    @Serializable @SerialName("pow")
    data class Pow(val base: DisplayNodeDto, val exp: DisplayNodeDto) : DisplayNodeKindDto

    @Serializable @SerialName("root")
    data class Root(
        val degree: DisplayNodeDto? = null,
        val radicand: DisplayNodeDto,
    ) : DisplayNodeKindDto

    @Serializable @SerialName("delimited")
    data class Delimited(val kind: DelimKindDto, val inner: DisplayNodeDto) : DisplayNodeKindDto

    @Serializable @SerialName("func")
    data class Func(
        val name: String,
        val order: Int,
        val base: DisplayNodeDto? = null,
        val exp: DisplayNodeDto? = null,
        val args: List<DisplayNodeDto>,
    ) : DisplayNodeKindDto

    @Serializable @SerialName("deriv")
    data class Deriv(
        val order: Int,
        @SerialName("var") val variable: String? = null,
        val body: DisplayNodeDto,
    ) : DisplayNodeKindDto

    @Serializable @SerialName("prime")
    data class Prime(val order: Int, val base: DisplayNodeDto) : DisplayNodeKindDto

    @Serializable @SerialName("limit")
    data class Limit(
        @SerialName("var") val variable: String? = null,
        val point: DisplayNodeDto,
        val dir: LimitDirDto,
        val body: DisplayNodeDto,
    ) : DisplayNodeKindDto

    @Serializable @SerialName("integral")
    data class Integral(
        val lower: DisplayNodeDto? = null,
        val upper: DisplayNodeDto? = null,
        val body: DisplayNodeDto,
        @SerialName("var") val variable: String? = null,
    ) : DisplayNodeKindDto

    @Serializable @SerialName("eval_bar")
    data class EvalBar(
        val body: DisplayNodeDto,
        @SerialName("var") val variable: String? = null,
        val lower: DisplayNodeDto,
        val upper: DisplayNodeDto,
    ) : DisplayNodeKindDto

    @Serializable @SerialName("sigma")
    data class Sigma(
        @SerialName("var") val variable: String,
        val lower: DisplayNodeDto,
        val upper: DisplayNodeDto,
        val body: DisplayNodeDto,
    ) : DisplayNodeKindDto

    @Serializable @SerialName("matrix")
    data class Matrix(
        val delim: MatrixDelimDto,
        @SerialName("augmented_col") val augmentedCol: Int? = null,
        val rows: List<List<DisplayNodeDto>>,
    ) : DisplayNodeKindDto

    @Serializable @SerialName("stack")
    data class Stack(val delim: StackDelimDto, val rows: List<DisplayNodeDto>) : DisplayNodeKindDto

    @Serializable @SerialName("interval_set")
    data class IntervalSet(val items: List<IntervalItemDto>) : DisplayNodeKindDto

    @Serializable @SerialName("binom")
    data class Binom(
        val kind: BinomKindDto,
        val n: DisplayNodeDto,
        val r: DisplayNodeDto,
    ) : DisplayNodeKindDto

    @Serializable @SerialName("rel")
    data class Rel(
        val op: RelOpDto,
        val left: DisplayNodeDto,
        val right: DisplayNodeDto,
    ) : DisplayNodeKindDto
}

@Serializable
@JsonClassDiscriminator("k")
sealed interface TextSpanDto {
    @Serializable @SerialName("text")
    data class Text(val text: String) : TextSpanDto

    @Serializable @SerialName("math")
    data class Math(val display: DisplayNodeDto) : TextSpanDto
}

/** Strict FFI codec used for every Rust↔Kotlin DTO v2 payload. */
object FfiJson {
    val codec: Json = Json {
        ignoreUnknownKeys = true
        encodeDefaults = true
        explicitNulls = false
        isLenient = false
    }
}
