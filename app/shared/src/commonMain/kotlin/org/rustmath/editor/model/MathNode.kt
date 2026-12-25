package org.rustmath.editor.model

import kotlinx.serialization.SerialName
import kotlinx.serialization.Serializable
import kotlinx.serialization.Transient
import kotlin.concurrent.Volatile

@Serializable
enum class TokenKind {
    DIGIT,
    DECIMAL,
    VARIABLE,
    CONSTANT,
    OPERATOR,
    RELATION,
    COMMA,
    LPAREN,
    RPAREN,
    POSTFIX,
}

@Serializable
enum class LimitDirection {
    BOTH,
    LEFT,
    RIGHT,
}

@Serializable
enum class BinomKind {
    CHOOSE,
    PERMUTATION,
}

@Serializable
data class RowNode(
    val children: List<MathNode> = emptyList(),
) {
    // Thread-safe per-row RowAnalysis cache excluded from equality, copy, and JSON serialization.
    // Callers must pass immutable/unmutated lists so cached analysis never goes stale.
    @Transient
    @Volatile
    internal var analysisCache: Any? = null

    val isEmpty: Boolean get() = children.isEmpty()
    val size: Int get() = children.size

    fun containsEmptySlots(): Boolean {
        if (children.isEmpty()) return true
        return children.any { it.containsEmptySlots() }
    }

    fun firstEmptySlotPath(prefix: SlotPath = SlotPath()): SlotPath? {
        if (children.isEmpty()) return prefix
        for ((idx, child) in children.withIndex()) {
            for (slotIdx in child.activeSlotIndices()) {
                val found = child.slotAt(slotIdx).firstEmptySlotPath(prefix.child(idx, slotIdx))
                if (found != null) return found
            }
        }
        return null
    }
}

@Serializable
sealed interface MathNode {
    /** Exclusive upper bound on fixed slot indices for this node. */
    val slotCount: Int get() = 0
    val primarySlotIndex: Int get() = 0

    /** Whether fixed slot index [index] is currently present on this node. */
    fun hasSlot(index: Int): Boolean = index in 0 until slotCount

    /** Active fixed slot indices in visual reading order. */
    fun activeSlotIndices(): List<Int> =
        if (slotCount == 0) emptyList() else (0 until slotCount).filter(::hasSlot)

    fun slotAtOrNull(index: Int): RowNode? = if (hasSlot(index)) slotAt(index) else null

    fun slotAt(index: Int): RowNode {
        error("Node ${this::class.simpleName} has no slot at index $index")
    }

    fun withSlot(index: Int, newSlot: RowNode): MathNode {
        error("Node ${this::class.simpleName} has no slot at index $index")
    }

    fun containsEmptySlots(): Boolean =
        activeSlotIndices().any { slotAt(it).containsEmptySlots() }

    @Serializable
    @SerialName("token")
    data class Token(
        val kind: TokenKind,
        val text: String,
    ) : MathNode

    @Serializable
    @SerialName("fraction")
    data class Fraction(
        val num: RowNode = RowNode(),
        val den: RowNode = RowNode(),
    ) : MathNode {
        override val slotCount: Int get() = 2
        override val primarySlotIndex: Int get() = 0
        override fun slotAt(index: Int): RowNode = when (index) {
            0 -> num
            1 -> den
            else -> error("Invalid Fraction slot $index")
        }

        override fun withSlot(index: Int, newSlot: RowNode): MathNode = when (index) {
            0 -> copy(num = newSlot)
            1 -> copy(den = newSlot)
            else -> error("Invalid Fraction slot $index")
        }
    }

    @Serializable
    @SerialName("mixed_fraction")
    data class MixedFraction(
        val whole: RowNode = RowNode(),
        val num: RowNode = RowNode(),
        val den: RowNode = RowNode(),
    ) : MathNode {
        override val slotCount: Int get() = 3
        override val primarySlotIndex: Int get() = 0
        override fun slotAt(index: Int): RowNode = when (index) {
            0 -> whole
            1 -> num
            2 -> den
            else -> error("Invalid MixedFraction slot $index")
        }

        override fun withSlot(index: Int, newSlot: RowNode): MathNode = when (index) {
            0 -> copy(whole = newSlot)
            1 -> copy(num = newSlot)
            2 -> copy(den = newSlot)
            else -> error("Invalid MixedFraction slot $index")
        }
    }

    @Serializable
    @SerialName("sup")
    data class Sup(
        val exp: RowNode = RowNode(),
    ) : MathNode {
        override val slotCount: Int get() = 1
        override val primarySlotIndex: Int get() = 0
        override fun slotAt(index: Int): RowNode = when (index) {
            0 -> exp
            else -> error("Invalid Sup slot $index")
        }

        override fun withSlot(index: Int, newSlot: RowNode): MathNode = when (index) {
            0 -> copy(exp = newSlot)
            else -> error("Invalid Sup slot $index")
        }
    }

    @Serializable
    @SerialName("sub")
    data class Sub(
        val sub: RowNode = RowNode(),
    ) : MathNode {
        override val slotCount: Int get() = 1
        override val primarySlotIndex: Int get() = 0
        override fun slotAt(index: Int): RowNode = when (index) {
            0 -> sub
            else -> error("Invalid Sub slot $index")
        }

        override fun withSlot(index: Int, newSlot: RowNode): MathNode = when (index) {
            0 -> copy(sub = newSlot)
            else -> error("Invalid Sub slot $index")
        }
    }

    /**
     * Unified radical node with fixed slot indices: `0 = degree` (optional), `1 = radicand` (required).
     */
    @Serializable
    @SerialName("root")
    data class Root(
        val degree: RowNode? = null,
        val radicand: RowNode = RowNode(),
    ) : MathNode {
        override val slotCount: Int get() = 2
        override val primarySlotIndex: Int get() = 1
        override fun hasSlot(index: Int): Boolean = when (index) {
            0 -> degree != null
            1 -> true
            else -> false
        }

        override fun slotAt(index: Int): RowNode = when (index) {
            0 -> requireNotNull(degree) { "Root has no active degree slot" }
            1 -> radicand
            else -> error("Invalid Root slot $index")
        }

        override fun withSlot(index: Int, newSlot: RowNode): MathNode = when (index) {
            0 -> copy(degree = newSlot)
            1 -> copy(radicand = newSlot)
            else -> error("Invalid Root slot $index")
        }
    }

    @Serializable
    @SerialName("abs")
    data class Abs(
        val inner: RowNode = RowNode(),
    ) : MathNode {
        override val slotCount: Int get() = 1
        override val primarySlotIndex: Int get() = 0
        override fun slotAt(index: Int): RowNode = when (index) {
            0 -> inner
            else -> error("Invalid Abs slot $index")
        }

        override fun withSlot(index: Int, newSlot: RowNode): MathNode = when (index) {
            0 -> copy(inner = newSlot)
            else -> error("Invalid Abs slot $index")
        }
    }

    /**
     * Prefix function head (e.g. `sin`, `cos`, `tan`, `ln`, `log10`, `log`, `det`, `real`, `imag`, `conj`).
     * Followed in the same [RowNode] by optional `Sub`/`Sup` modifiers and either fluid `(...)` or an implicit argument.
     */
    @Serializable
    @SerialName("func_head")
    data class FuncHead(
        val name: String,
    ) : MathNode

    /**
     * Prefix Leibniz derivative operator `d^n / d[var]^n` with fixed slot indices:
     * `0 = order` (optional, mirrored read-only in denominator), `1 = variable`.
     */
    @Serializable
    @SerialName("deriv_head")
    data class DerivHead(
        val order: RowNode? = null,
        val variable: RowNode = RowNode(listOf(Token(TokenKind.VARIABLE, "x"))),
    ) : MathNode {
        override val slotCount: Int get() = 2
        override val primarySlotIndex: Int get() = 1
        override fun hasSlot(index: Int): Boolean = when (index) {
            0 -> order != null
            1 -> true
            else -> false
        }

        override fun slotAt(index: Int): RowNode = when (index) {
            0 -> requireNotNull(order) { "DerivHead has no active order slot" }
            1 -> variable
            else -> error("Invalid DerivHead slot $index")
        }

        override fun withSlot(index: Int, newSlot: RowNode): MathNode = when (index) {
            0 -> copy(order = newSlot)
            1 -> copy(variable = newSlot)
            else -> error("Invalid DerivHead slot $index")
        }
    }

    /**
     * Prefix limit operator `lim_{var -> target[±]}` with fixed slots: `0 = variable`, `1 = target`.
     */
    @Serializable
    @SerialName("limit_head")
    data class LimitHead(
        val variable: RowNode = RowNode(listOf(Token(TokenKind.VARIABLE, "x"))),
        val target: RowNode = RowNode(),
        val direction: LimitDirection = LimitDirection.BOTH,
    ) : MathNode {
        override val slotCount: Int get() = 2
        override val primarySlotIndex: Int get() = 1
        override fun slotAt(index: Int): RowNode = when (index) {
            0 -> variable
            1 -> target
            else -> error("Invalid LimitHead slot $index")
        }

        override fun withSlot(index: Int, newSlot: RowNode): MathNode = when (index) {
            0 -> copy(variable = newSlot)
            1 -> copy(target = newSlot)
            else -> error("Invalid LimitHead slot $index")
        }
    }

    /**
     * Prefix finite summation operator `Σ_{var=lower}^{upper}` with fixed slots: `0 = variable`, `1 = lower`, `2 = upper`.
     */
    @Serializable
    @SerialName("sigma_head")
    data class SigmaHead(
        val variable: RowNode = RowNode(listOf(Token(TokenKind.VARIABLE, "k"))),
        val lower: RowNode = RowNode(listOf(Token(TokenKind.DIGIT, "1"))),
        val upper: RowNode = RowNode(),
    ) : MathNode {
        override val slotCount: Int get() = 3
        override val primarySlotIndex: Int get() = 2
        override fun slotAt(index: Int): RowNode = when (index) {
            0 -> variable
            1 -> lower
            2 -> upper
            else -> error("Invalid SigmaHead slot $index")
        }

        override fun withSlot(index: Int, newSlot: RowNode): MathNode = when (index) {
            0 -> copy(variable = newSlot)
            1 -> copy(lower = newSlot)
            2 -> copy(upper = newSlot)
            else -> error("Invalid SigmaHead slot $index")
        }
    }

    /**
     * Combinatorial choose (`C_n^k`) / permutation (`A_n^k`) node with fixed slots: `0 = n`, `1 = k`.
     */
    @Serializable
    @SerialName("binom")
    data class Binom(
        val kind: BinomKind = BinomKind.CHOOSE,
        val n: RowNode = RowNode(),
        val k: RowNode = RowNode(),
    ) : MathNode {
        override val slotCount: Int get() = 2
        override val primarySlotIndex: Int get() = 0
        override fun slotAt(index: Int): RowNode = when (index) {
            0 -> n
            1 -> k
            else -> error("Invalid Binom slot $index")
        }

        override fun withSlot(index: Int, newSlot: RowNode): MathNode = when (index) {
            0 -> copy(n = newSlot)
            1 -> copy(k = newSlot)
            else -> error("Invalid Binom slot $index")
        }
    }

    /**
     * Rectangular 2D matrix node with row-major slot addressing (`slotIndex = r * colCount + c`).
     */
    @Serializable
    @SerialName("matrix")
    data class MatrixNode(
        val rows: List<List<RowNode>> = defaultGrid(2, 2),
    ) : MathNode {
        init {
            require(rows.isNotEmpty() && rows.first().isNotEmpty()) { "MatrixNode must be at least 1x1" }
            val cols = rows.first().size
            require(rows.all { it.size == cols }) { "MatrixNode rows must have uniform column count" }
        }

        val rowCount: Int get() = rows.size
        val colCount: Int get() = rows.first().size
        override val slotCount: Int get() = rowCount * colCount
        override val primarySlotIndex: Int get() = 0

        fun rowOf(slotIndex: Int): Int = slotIndex / colCount
        fun colOf(slotIndex: Int): Int = slotIndex % colCount
        fun slotIndexOf(row: Int, col: Int): Int = row * colCount + col

        override fun slotAt(index: Int): RowNode {
            require(index in 0 until slotCount) { "Invalid MatrixNode slot $index" }
            return rows[index / colCount][index % colCount]
        }

        override fun withSlot(index: Int, newSlot: RowNode): MathNode {
            require(index in 0 until slotCount) { "Invalid MatrixNode slot $index" }
            val r = index / colCount
            val c = index % colCount
            val updatedRow = rows[r].toMutableList().also { it[c] = newSlot }
            val updatedRows = rows.toMutableList().also { it[r] = updatedRow.toList() }
            return copy(rows = updatedRows.toList())
        }

        companion object {
            const val MAX_DIM = 5
            fun defaultGrid(rowCount: Int, colCount: Int): List<List<RowNode>> =
                List(rowCount) { List(colCount) { RowNode() } }
        }
    }

    @Serializable
    @SerialName("system")
    data class SystemNode(
        val rows: List<RowNode> = listOf(RowNode(), RowNode()), val isUnion: Boolean = false,
    ) : MathNode {
        override val slotCount: Int get() = rows.size
        override val primarySlotIndex: Int get() = 0
        override fun slotAt(index: Int): RowNode = rows[index]
        override fun withSlot(index: Int, newSlot: RowNode): MathNode {
            val updated = rows.toMutableList()
            updated[index] = newSlot
            return copy(rows = updated.toList())
        }
    }

    /**
     * Integral node with fixed slot indices so toggling bounds never shifts paths:
     * `0 = lower` (optional), `1 = upper` (optional), `2 = body`, `3 = variable`.
     */
    @Serializable
    @SerialName("integral")
    data class IntegralNode(
        val lower: RowNode? = null,
        val upper: RowNode? = null,
        val body: RowNode = RowNode(),
        val variable: RowNode = RowNode(listOf(Token(TokenKind.VARIABLE, "x"))),
    ) : MathNode {
        val isDefinite: Boolean get() = lower != null && upper != null
        override val slotCount: Int get() = 4
        override val primarySlotIndex: Int get() = 2
        override fun hasSlot(index: Int): Boolean = when (index) {
            0 -> lower != null
            1 -> upper != null
            2, 3 -> true
            else -> false
        }

        override fun slotAt(index: Int): RowNode = when (index) {
            0 -> requireNotNull(lower) { "IntegralNode has no active lower slot" }
            1 -> requireNotNull(upper) { "IntegralNode has no active upper slot" }
            2 -> body
            3 -> variable
            else -> error("Invalid IntegralNode slot $index")
        }

        override fun withSlot(index: Int, newSlot: RowNode): MathNode = when (index) {
            0 -> copy(lower = newSlot)
            1 -> copy(upper = newSlot)
            2 -> copy(body = newSlot)
            3 -> copy(variable = newSlot)
            else -> error("Invalid IntegralNode slot $index")
        }
    }
}

fun MathNode.allSlotsEmpty(): Boolean {
    val active = activeSlotIndices()
    if (active.isEmpty()) return false
    return active.all { slotAt(it).isEmpty }
}

fun MathNode.isAdditiveOrRelationToken(): Boolean =
    this is MathNode.Token && (
        kind == TokenKind.RELATION ||
            kind == TokenKind.COMMA ||
            (kind == TokenKind.OPERATOR && (text == "+" || text == "-" || text == "−"))
        )

fun MathNode.isRelationToken(): Boolean =
    this is MathNode.Token && kind == TokenKind.RELATION

fun MathNode.isBinaryOperatorToken(): Boolean =
    this is MathNode.Token && kind == TokenKind.OPERATOR

fun MathNode.isLParen(): Boolean =
    this is MathNode.Token && kind == TokenKind.LPAREN

fun MathNode.isRParen(): Boolean =
    this is MathNode.Token && kind == TokenKind.RPAREN

fun MathNode.isPostfixModifier(): Boolean =
    this is MathNode.Sup ||
        this is MathNode.Sub ||
        (this is MathNode.Token && kind == TokenKind.POSTFIX)

fun MathNode.isPrefixHead(): Boolean =
    this is MathNode.FuncHead ||
        this is MathNode.DerivHead ||
        this is MathNode.LimitHead ||
        this is MathNode.SigmaHead

fun digitToken(ch: Char): MathNode.Token = MathNode.Token(TokenKind.DIGIT, ch.toString())
fun varToken(name: String): MathNode.Token = MathNode.Token(TokenKind.VARIABLE, name)
fun constToken(symbol: String): MathNode.Token = MathNode.Token(TokenKind.CONSTANT, symbol)
fun opToken(symbol: String): MathNode.Token = MathNode.Token(TokenKind.OPERATOR, symbol)
fun relToken(symbol: String): MathNode.Token = MathNode.Token(TokenKind.RELATION, symbol)
fun lparenToken(): MathNode.Token = MathNode.Token(TokenKind.LPAREN, "(")
fun rparenToken(): MathNode.Token = MathNode.Token(TokenKind.RPAREN, ")")
fun postfixToken(symbol: String): MathNode.Token = MathNode.Token(TokenKind.POSTFIX, symbol)
