package org.rustmath.editor.io

import kotlinx.serialization.json.JsonArray
import kotlinx.serialization.json.JsonElement
import kotlinx.serialization.json.JsonObject
import kotlinx.serialization.json.intOrNull
import kotlinx.serialization.json.jsonPrimitive
import org.rustmath.editor.analysis.RowAnalyzer
import org.rustmath.editor.model.BinomKind
import org.rustmath.editor.model.Cursor
import org.rustmath.editor.model.EditorSnapshot
import org.rustmath.editor.model.LimitDirection
import org.rustmath.editor.model.MathNode
import org.rustmath.editor.model.RowNode
import org.rustmath.editor.model.Selection
import org.rustmath.editor.model.SlotPath
import org.rustmath.editor.model.SlotStep
import org.rustmath.editor.model.TokenKind
import org.rustmath.editor.model.TreeOps
import org.rustmath.editor.model.digitToken
import org.rustmath.editor.model.lparenToken
import org.rustmath.editor.model.postfixToken
import org.rustmath.editor.model.rparenToken
import org.rustmath.editor.model.varToken
import org.rustmath.model.SolverJson

/**
 * Lightweight JSON-tree migrator converting persisted schema v1/v2/v3 snapshots (`power`, `parens`,
 * `sqrt`, `nth_root`, `func`, `deriv`, `limit`, legacy `integral` slot indices, and v1 `log` arg order)
 * into schema v4 (AST v2 + prefix heads).
 */
object AstV1Migrator {
    fun migrateRowJson(rowElement: JsonElement?, schemaVersion: Int): RowNode {
        val obj = rowElement as? JsonObject ?: return RowNode()
        val children = obj["children"] as? JsonArray ?: return RowNode()
        val out = mutableListOf<MathNode>()
        for (elem in children) {
            out.addAll(migrateNodeJson(elem as? JsonObject ?: continue, schemaVersion))
        }
        return RowNode(out.toList())
    }

    fun migrateSnapshotJson(snapshotElement: JsonElement?, schemaVersion: Int): EditorSnapshot {
        val obj = snapshotElement as? JsonObject ?: return EditorSnapshot()
        val rootObj = obj["root"]
        val migratedRoot = migrateRowJson(rootObj, schemaVersion)
        val selObj = obj["selection"] as? JsonObject
        val anchor = migrateCursorJson(selObj?.get("anchor"), rootObj, migratedRoot, schemaVersion)
        val focus = migrateCursorJson(selObj?.get("focus"), rootObj, migratedRoot, schemaVersion)
        return EditorSnapshot(
            root = migratedRoot,
            selection = Selection(
                anchor = TreeOps.clampCursor(migratedRoot, anchor),
                focus = TreeOps.clampCursor(migratedRoot, focus),
            ),
        )
    }

    fun migrateHistoryRoot(protocol: String, fallbackRootJson: JsonElement?, schemaVersion: Int): RowNode {
        if (protocol.isNotBlank()) {
            val parsed = TextToAstParser.parse(protocol)
            if (!parsed.isEmpty) return parsed
        }
        return migrateRowJson(fallbackRootJson, schemaVersion)
    }

    private fun migrateNodeJson(obj: JsonObject, schemaVersion: Int): List<MathNode> {
        val type = obj["type"]?.jsonPrimitive?.content ?: return emptyList()
        return when (type) {
            "token" -> listOf(migrateToken(obj))
            "fraction" -> listOf(
                MathNode.Fraction(
                    num = migrateRowJson(obj["num"], schemaVersion),
                    den = migrateRowJson(obj["den"], schemaVersion),
                ),
            )

            "power" -> {
                val base = migrateRowJson(obj["base"], schemaVersion)
                val exp = migrateRowJson(obj["exp"], schemaVersion)
                wrapPowerBaseIfNeeded(base) + MathNode.Sup(exp)
            }

            "sup" -> listOf(MathNode.Sup(migrateRowJson(obj["exp"], schemaVersion)))
            "sub" -> listOf(MathNode.Sub(migrateRowJson(obj["sub"], schemaVersion)))

            "parens" -> {
                val inner = migrateRowJson(obj["inner"], schemaVersion)
                listOf(lparenToken()) + inner.children + rparenToken()
            }

            "sqrt" -> listOf(MathNode.Root(degree = null, radicand = migrateRowJson(obj["radicand"], schemaVersion)))
            "nth_root" -> listOf(
                MathNode.Root(
                    degree = migrateRowJson(obj["degree"], schemaVersion),
                    radicand = migrateRowJson(obj["radicand"], schemaVersion),
                ),
            )

            "root" -> listOf(
                MathNode.Root(
                    degree = obj["degree"]?.takeIf { it is JsonObject }?.let { migrateRowJson(it, schemaVersion) },
                    radicand = migrateRowJson(obj["radicand"], schemaVersion),
                ),
            )

            "abs" -> listOf(MathNode.Abs(migrateRowJson(obj["inner"], schemaVersion)))
            "func" -> migrateFunc(obj, schemaVersion)
            "func_head" -> {
                val raw = obj["name"]?.jsonPrimitive?.content ?: "sin"
                listOf(MathNode.FuncHead(AstCallBuilders.canonicalFuncName(raw)))
            }
            "deriv" -> {
                val variable = migrateRowJson(obj["variable"], schemaVersion)
                val body = migrateRowJson(obj["body"], schemaVersion)
                listOf(MathNode.DerivHead(order = null, variable = variable), lparenToken()) + body.children + rparenToken()
            }

            "deriv_head" -> listOf(
                MathNode.DerivHead(
                    order = obj["order"]?.takeIf { it is JsonObject }?.let { migrateRowJson(it, schemaVersion) },
                    variable = migrateRowJson(obj["variable"], schemaVersion),
                ),
            )

            "limit" -> {
                val dirName = obj["direction"]?.jsonPrimitive?.content ?: "BOTH"
                val dir = runCatching { LimitDirection.valueOf(dirName) }.getOrDefault(LimitDirection.BOTH)
                val head = MathNode.LimitHead(
                    variable = migrateRowJson(obj["variable"], schemaVersion),
                    target = migrateRowJson(obj["target"], schemaVersion),
                    direction = dir,
                )
                val body = migrateRowJson(obj["body"], schemaVersion)
                listOf(head, lparenToken()) + body.children + rparenToken()
            }

            "limit_head" -> {
                val dirName = obj["direction"]?.jsonPrimitive?.content ?: "BOTH"
                val dir = runCatching { LimitDirection.valueOf(dirName) }.getOrDefault(LimitDirection.BOTH)
                listOf(
                    MathNode.LimitHead(
                        variable = migrateRowJson(obj["variable"], schemaVersion),
                        target = migrateRowJson(obj["target"], schemaVersion),
                        direction = dir,
                    ),
                )
            }

            "sigma_head" -> listOf(
                MathNode.SigmaHead(
                    variable = migrateRowJson(obj["variable"], schemaVersion),
                    lower = migrateRowJson(obj["lower"], schemaVersion),
                    upper = migrateRowJson(obj["upper"], schemaVersion),
                ),
            )

            "binom" -> {
                val kindName = obj["kind"]?.jsonPrimitive?.content ?: "CHOOSE"
                val kind = runCatching { BinomKind.valueOf(kindName) }.getOrDefault(BinomKind.CHOOSE)
                listOf(
                    MathNode.Binom(
                        kind = kind,
                        n = migrateRowJson(obj["n"], schemaVersion),
                        k = migrateRowJson(obj["k"], schemaVersion),
                    ),
                )
            }

            "matrix" -> migrateMatrix(obj, schemaVersion)
            "system" -> {
                val rows = (obj["rows"] as? JsonArray)?.map { migrateRowJson(it, schemaVersion) } ?: listOf(RowNode(), RowNode())
                listOf(MathNode.SystemNode(rows))
            }

            "integral" -> {
                val low = obj["lower"]?.takeIf { it is JsonObject }?.let { migrateRowJson(it, schemaVersion) }
                val up = obj["upper"]?.takeIf { it is JsonObject }?.let { migrateRowJson(it, schemaVersion) }
                val definite = low != null && up != null
                listOf(
                    MathNode.IntegralNode(
                        lower = if (definite) low else null,
                        upper = if (definite) up else null,
                        body = migrateRowJson(obj["body"], schemaVersion),
                        variable = migrateRowJson(obj["variable"], schemaVersion),
                    ),
                )
            }

            else -> runCatching { listOf(SolverJson.codec.decodeFromJsonElement(MathNode.serializer(), obj)) }.getOrDefault(emptyList())
        }
    }

    private fun migrateMatrix(obj: JsonObject, schemaVersion: Int): List<MathNode> {
        val rawRows = obj["rows"] as? JsonArray ?: return emptyList()
        val rows = rawRows.mapNotNull { rowArr ->
            (rowArr as? JsonArray)?.map { cell -> migrateRowJson(cell, schemaVersion) }
        }
        if (rows.isEmpty() || rows.first().isEmpty()) return emptyList()
        val cols = rows.maxOf { it.size }
        val uniform = rows.map { r -> if (r.size == cols) r else r + List(cols - r.size) { RowNode() } }
        return listOf(MathNode.MatrixNode(uniform))
    }

    private fun migrateToken(obj: JsonObject): MathNode.Token {
        val kindStr = obj["kind"]?.jsonPrimitive?.content ?: "VARIABLE"
        val text = obj["text"]?.jsonPrimitive?.content ?: ""
        val kind = runCatching { TokenKind.valueOf(kindStr) }.getOrDefault(TokenKind.VARIABLE)
        return MathNode.Token(kind, text)
    }

    private fun migrateFunc(obj: JsonObject, schemaVersion: Int): List<MathNode> {
        val name = obj["name"]?.jsonPrimitive?.content ?: return emptyList()
        val args = (obj["args"] as? JsonArray)?.map { migrateRowJson(it, schemaVersion) } ?: listOf(RowNode())
        return when (name) {
            "log" -> {
                if (args.size == 2) {
                    val (base, arg) = if (schemaVersion < 2) args[1] to args[0] else args[0] to args[1]
                    listOf(MathNode.FuncHead("log"), MathNode.Sub(base), lparenToken()) + arg.children + rparenToken()
                } else {
                    val arg = args.getOrElse(0) { RowNode() }
                    listOf(MathNode.FuncHead("log10"), lparenToken()) + arg.children + rparenToken()
                }
            }

            "choose" -> listOf(MathNode.Binom(BinomKind.CHOOSE, args.getOrElse(0) { RowNode() }, args.getOrElse(1) { RowNode() }))
            "permutation" -> listOf(MathNode.Binom(BinomKind.PERMUTATION, args.getOrElse(0) { RowNode() }, args.getOrElse(1) { RowNode() }))
            "factorial" -> wrapPowerBaseIfNeeded(args.getOrElse(0) { RowNode() }) + postfixToken("!")
            "deg" -> wrapPowerBaseIfNeeded(args.getOrElse(0) { RowNode() }) + postfixToken("°")
            "derivation_prime" -> wrapPowerBaseIfNeeded(args.getOrElse(0) { RowNode() }) + postfixToken("′")
            "derivation2_prime" -> wrapPowerBaseIfNeeded(args.getOrElse(0) { RowNode() }) + postfixToken("′") + postfixToken("′")
            "nderivation_diff" -> {
                val variable = args.getOrElse(0) { RowNode(listOf(varToken("x"))) }
                val order = args.getOrElse(1) { RowNode(listOf(digitToken('2'))) }
                val body = args.getOrElse(2) { RowNode() }
                listOf(MathNode.DerivHead(order = order, variable = variable), lparenToken()) + body.children + rparenToken()
            }

            "sigma_def" -> {
                val variable = args.getOrElse(0) { RowNode(listOf(varToken("k"))) }
                val lower = args.getOrElse(1) { RowNode(listOf(digitToken('1'))) }
                val upper = args.getOrElse(2) { RowNode() }
                val body = args.getOrElse(3) { RowNode() }
                listOf(MathNode.SigmaHead(variable, lower, upper), lparenToken()) + body.children + rparenToken()
            }

            "mat" -> AstCallBuilders.build("mat", args)
            "mat_row" -> AstCallBuilders.build("mat_row", args)
            else -> {
                val arg = args.getOrElse(0) { RowNode() }
                listOf(MathNode.FuncHead(name), lparenToken()) + arg.children + rparenToken()
            }
        }
    }

    private fun wrapPowerBaseIfNeeded(base: RowNode): List<MathNode> {
        if (base.isEmpty) return emptyList()
        if (base.size == 1 && base.children[0] is MathNode.Token) return base.children
        if (base.children.all { it is MathNode.Token && (it.kind == TokenKind.DIGIT || it.kind == TokenKind.DECIMAL) }) {
            return base.children
        }
        if (RowAnalyzer.analyze(base).isOuterMatchedPair(0, base.size)) return base.children
        return listOf(lparenToken()) + base.children + rparenToken()
    }

    private fun migrateCursorJson(
        cursorElement: JsonElement?,
        legacyRootJson: JsonElement?,
        migratedRoot: RowNode,
        schemaVersion: Int,
    ): Cursor {
        val obj = cursorElement as? JsonObject ?: return Cursor(SlotPath(), migratedRoot.size)
        val rawIdx = obj["index"]?.jsonPrimitive?.intOrNull ?: migratedRoot.size
        val pathObj = obj["path"] as? JsonObject
        val rawSteps = pathObj?.get("steps") as? JsonArray ?: return Cursor(SlotPath(), rawIdx)
        val mappedSteps = mutableListOf<SlotStep>()
        var legacyRowObj = legacyRootJson as? JsonObject
        for (stepElem in rawSteps) {
            val stepObj = stepElem as? JsonObject ?: break
            val nodeIdx = stepObj["nodeIndex"]?.jsonPrimitive?.intOrNull ?: break
            val slotIdx = stepObj["slotIndex"]?.jsonPrimitive?.intOrNull ?: break
            val legacyChildren = legacyRowObj?.get("children") as? JsonArray
            val legacyNode = legacyChildren?.getOrNull(nodeIdx) as? JsonObject ?: break
            val type = legacyNode["type"]?.jsonPrimitive?.content ?: break
            val remappedSlot = when (type) {
                "sqrt" -> 1
                "integral" -> {
                    val definite = legacyNode["lower"] is JsonObject && legacyNode["upper"] is JsonObject
                    if (schemaVersion < 3 && !definite && slotIdx in 0..1) slotIdx + 2 else slotIdx
                }

                "power", "parens", "func", "deriv", "limit" -> return Cursor(SlotPath(), migratedRoot.size)
                else -> slotIdx
            }
            mappedSteps.add(SlotStep(nodeIdx, remappedSlot))
            legacyRowObj = legacySlotJson(legacyNode, slotIdx, schemaVersion)
        }
        val candidate = Cursor(SlotPath(mappedSteps), rawIdx)
        return if (TreeOps.rowAt(migratedRoot, candidate.path) != null) {
            TreeOps.clampCursor(migratedRoot, candidate)
        } else {
            Cursor(SlotPath(), migratedRoot.size)
        }
    }

    private fun legacySlotJson(nodeObj: JsonObject, slotIdx: Int, schemaVersion: Int): JsonObject? {
        val type = nodeObj["type"]?.jsonPrimitive?.content ?: return null
        return when (type) {
            "fraction" -> (if (slotIdx == 0) nodeObj["num"] else nodeObj["den"]) as? JsonObject
            "sqrt" -> nodeObj["radicand"] as? JsonObject
            "nth_root", "root" -> (if (slotIdx == 0) nodeObj["degree"] else nodeObj["radicand"]) as? JsonObject
            "abs" -> nodeObj["inner"] as? JsonObject
            "system" -> (nodeObj["rows"] as? JsonArray)?.getOrNull(slotIdx) as? JsonObject
            "integral" -> {
                val definite = nodeObj["lower"] is JsonObject && nodeObj["upper"] is JsonObject
                when {
                    schemaVersion < 3 && !definite && slotIdx == 0 -> nodeObj["body"]
                    schemaVersion < 3 && !definite && slotIdx == 1 -> nodeObj["variable"]
                    slotIdx == 0 -> nodeObj["lower"]
                    slotIdx == 1 -> nodeObj["upper"]
                    slotIdx == 2 -> nodeObj["body"]
                    else -> nodeObj["variable"]
                } as? JsonObject
            }

            else -> null
        }
    }
}
