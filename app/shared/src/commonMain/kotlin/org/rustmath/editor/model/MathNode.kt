package org.rustmath.editor.model

import kotlinx.serialization.SerialName
import kotlinx.serialization.Serializable

@Serializable
enum class TokenKind {
    DIGIT,
    DECIMAL,
    VARIABLE,
    CONSTANT,
    OPERATOR,
    RELATION,
    COMMA,
}

@Serializable
enum class LimitDirection {
    BOTH,
    LEFT,
    RIGHT,
}

@Serializable
data class RowNode(
    val children: List<MathNode> = emptyList(),
) {
    val isEmpty: Boolean get() = children.isEmpty()
    val size: Int get() = children.size

    fun containsEmptySlots(): Boolean {
        if (children.isEmpty()) return true
        return children.any { it.containsEmptySlots() }
    }

    fun firstEmptySlotPath(prefix: SlotPath = SlotPath()): SlotPath? {
        if (children.isEmpty()) return prefix
        for ((idx, child) in children.withIndex()) {
            for (slotIdx in 0 until child.slotCount) {
                val found = child.slotAt(slotIdx).firstEmptySlotPath(prefix.child(idx, slotIdx))
                if (found != null) return found
            }
        }
        return null
    }
}

@Serializable
sealed interface MathNode {
    val slotCount: Int get() = 0
    val primarySlotIndex: Int get() = 0

    fun slotAt(index: Int): RowNode {
        error("Node ${this::class.simpleName} has no slot at index $index")
    }

    fun withSlot(index: Int, newSlot: RowNode): MathNode {
        error("Node ${this::class.simpleName} has no slot at index $index")
    }

    fun containsEmptySlots(): Boolean {
        for (i in 0 until slotCount) {
            if (slotAt(i).containsEmptySlots()) return true
        }
        return false
    }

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
    @SerialName("power")
    data class Power(
        val base: RowNode = RowNode(),
        val exp: RowNode = RowNode(),
    ) : MathNode {
        override val slotCount: Int get() = 2
        override val primarySlotIndex: Int get() = 0
        override fun slotAt(index: Int): RowNode = when (index) {
            0 -> base
            1 -> exp
            else -> error("Invalid Power slot $index")
        }

        override fun withSlot(index: Int, newSlot: RowNode): MathNode = when (index) {
            0 -> copy(base = newSlot)
            1 -> copy(exp = newSlot)
            else -> error("Invalid Power slot $index")
        }
    }

    @Serializable
    @SerialName("sqrt")
    data class Sqrt(
        val radicand: RowNode = RowNode(),
    ) : MathNode {
        override val slotCount: Int get() = 1
        override val primarySlotIndex: Int get() = 0
        override fun slotAt(index: Int): RowNode = when (index) {
            0 -> radicand
            else -> error("Invalid Sqrt slot $index")
        }

        override fun withSlot(index: Int, newSlot: RowNode): MathNode = when (index) {
            0 -> copy(radicand = newSlot)
            else -> error("Invalid Sqrt slot $index")
        }
    }

    @Serializable
    @SerialName("nth_root")
    data class NthRoot(
        val degree: RowNode = RowNode(),
        val radicand: RowNode = RowNode(),
    ) : MathNode {
        override val slotCount: Int get() = 2
        override val primarySlotIndex: Int get() = 1
        override fun slotAt(index: Int): RowNode = when (index) {
            0 -> degree
            1 -> radicand
            else -> error("Invalid NthRoot slot $index")
        }

        override fun withSlot(index: Int, newSlot: RowNode): MathNode = when (index) {
            0 -> copy(degree = newSlot)
            1 -> copy(radicand = newSlot)
            else -> error("Invalid NthRoot slot $index")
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

    @Serializable
    @SerialName("parens")
    data class Parens(
        val inner: RowNode = RowNode(),
    ) : MathNode {
        override val slotCount: Int get() = 1
        override val primarySlotIndex: Int get() = 0
        override fun slotAt(index: Int): RowNode = when (index) {
            0 -> inner
            else -> error("Invalid Parens slot $index")
        }

        override fun withSlot(index: Int, newSlot: RowNode): MathNode = when (index) {
            0 -> copy(inner = newSlot)
            else -> error("Invalid Parens slot $index")
        }
    }

    @Serializable
    @SerialName("func")
    data class FuncCall(
        val name: String,
        val args: List<RowNode> = listOf(RowNode()),
    ) : MathNode {
        override val slotCount: Int get() = args.size
        // For 2-arg `log`, slot 0 is the subscript base (left) and slot 1 is the argument (right).
        override val primarySlotIndex: Int get() = if (name == "log" && args.size == 2) 1 else 0
        override fun slotAt(index: Int): RowNode = args[index]
        override fun withSlot(index: Int, newSlot: RowNode): MathNode {
            val updated = args.toMutableList()
            updated[index] = newSlot
            return copy(args = updated)
        }
    }

    @Serializable
    @SerialName("system")
    data class SystemNode(
        val rows: List<RowNode> = listOf(RowNode(), RowNode()),
    ) : MathNode {
        override val slotCount: Int get() = rows.size
        override val primarySlotIndex: Int get() = 0
        override fun slotAt(index: Int): RowNode = rows[index]
        override fun withSlot(index: Int, newSlot: RowNode): MathNode {
            val updated = rows.toMutableList()
            updated[index] = newSlot
            return copy(rows = updated)
        }
    }

    @Serializable
    @SerialName("deriv")
    data class DerivNode(
        val body: RowNode = RowNode(),
        val variable: RowNode = RowNode(listOf(Token(TokenKind.VARIABLE, "x"))),
    ) : MathNode {
        override val slotCount: Int get() = 2
        // Visual left-to-right order: slot 0 = d/d[variable] (left), slot 1 = (body) (right).
        override val primarySlotIndex: Int get() = 1
        override fun slotAt(index: Int): RowNode = when (index) {
            0 -> variable
            1 -> body
            else -> error("Invalid DerivNode slot $index")
        }

        override fun withSlot(index: Int, newSlot: RowNode): MathNode = when (index) {
            0 -> copy(variable = newSlot)
            1 -> copy(body = newSlot)
            else -> error("Invalid DerivNode slot $index")
        }
    }

    @Serializable
    @SerialName("limit")
    data class LimitNode(
        val variable: RowNode = RowNode(listOf(Token(TokenKind.VARIABLE, "x"))),
        val target: RowNode = RowNode(),
        val body: RowNode = RowNode(),
        val direction: LimitDirection = LimitDirection.BOTH,
    ) : MathNode {
        override val slotCount: Int get() = 3
        override val primarySlotIndex: Int get() = 2
        override fun slotAt(index: Int): RowNode = when (index) {
            0 -> variable
            1 -> target
            2 -> body
            else -> error("Invalid LimitNode slot $index")
        }

        override fun withSlot(index: Int, newSlot: RowNode): MathNode = when (index) {
            0 -> copy(variable = newSlot)
            1 -> copy(target = newSlot)
            2 -> copy(body = newSlot)
            else -> error("Invalid LimitNode slot $index")
        }
    }

    @Serializable
    @SerialName("integral")
    data class IntegralNode(
        val body: RowNode = RowNode(),
        val variable: RowNode = RowNode(listOf(Token(TokenKind.VARIABLE, "x"))),
        val lower: RowNode? = null,
        val upper: RowNode? = null,
    ) : MathNode {
        val isDefinite: Boolean get() = lower != null && upper != null
        override val slotCount: Int get() = if (isDefinite) 4 else 2
        override val primarySlotIndex: Int get() = 0
        override fun slotAt(index: Int): RowNode = when {
            !isDefinite && index == 0 -> body
            !isDefinite && index == 1 -> variable
            isDefinite && index == 0 -> lower!!
            isDefinite && index == 1 -> upper!!
            isDefinite && index == 2 -> body
            isDefinite && index == 3 -> variable
            else -> error("Invalid IntegralNode slot $index")
        }

        override fun withSlot(index: Int, newSlot: RowNode): MathNode = when {
            !isDefinite && index == 0 -> copy(body = newSlot)
            !isDefinite && index == 1 -> copy(variable = newSlot)
            isDefinite && index == 0 -> copy(lower = newSlot)
            isDefinite && index == 1 -> copy(upper = newSlot)
            isDefinite && index == 2 -> copy(body = newSlot)
            isDefinite && index == 3 -> copy(variable = newSlot)
            else -> error("Invalid IntegralNode slot $index")
        }
    }
}

fun MathNode.allSlotsEmpty(): Boolean {
    if (slotCount == 0) return false
    for (i in 0 until slotCount) {
        if (!slotAt(i).isEmpty) return false
    }
    return true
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

fun digitToken(ch: Char): MathNode.Token = MathNode.Token(TokenKind.DIGIT, ch.toString())
fun varToken(name: String): MathNode.Token = MathNode.Token(TokenKind.VARIABLE, name)
fun constToken(symbol: String): MathNode.Token = MathNode.Token(TokenKind.CONSTANT, symbol)
fun opToken(symbol: String): MathNode.Token = MathNode.Token(TokenKind.OPERATOR, symbol)
fun relToken(symbol: String): MathNode.Token = MathNode.Token(TokenKind.RELATION, symbol)
