package org.rustmath.editor.io

import kotlinx.serialization.json.JsonArray
import kotlinx.serialization.json.JsonElement
import kotlinx.serialization.json.JsonObject
import kotlinx.serialization.json.intOrNull
import kotlinx.serialization.json.jsonArray
import kotlinx.serialization.json.jsonObject
import kotlinx.serialization.json.jsonPrimitive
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
import org.rustmath.editor.model.lparenToken
import org.rustmath.editor.model.postfixToken
import org.rustmath.editor.model.rparenToken
import org.rustmath.model.SolverJson

/**
 * Lightweight JSON-tree migrator converting persisted schema v1/v2 snapshots (`power`, `parens`,
 * `sqrt`, `nth_root`, legacy `integral` slot indices, and v1 `log` arg order) into schema v3 (AST v2).
 *
 * History entries are reparsed from their canonical `protocol` strings; incomplete drafts are mapped
 * node-by-node (unknown/corrupt blobs trigger fail-closed backup in [org.rustmath.state.RustMathController]).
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
                val wrappedBase = wrapPowerBaseIfNeeded(base)
                wrappedBase + MathNode.Sup(exp)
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

            "matrix" -> {
                val rawRows = obj["rows"] as? JsonArray ?: return emptyList()
                val rows = rawRows.mapNotNull { rowArr ->
                    (rowArr as? JsonArray)?.map { cell -> migrateRowJson(cell, schemaVersion) }
                }
                if (rows.isEmpty() || rows.first().isEmpty()) return emptyList()
                val cols = rows.maxOf { it.size }
                val uniform = rows.map { r -> if (r.size == cols) r else r + List(cols - r.size) { RowNode() } }
                listOf(MathNode.MatrixNode(uniform))
            }

            "system" -> {
                val rows = (obj["rows"] as? JsonArray)?.map { migrateRowJson(it, schemaVersion) } ?: listOf(RowNode(), RowNode())
                listOf(MathNode.SystemNode(rows))
            }

            "deriv" -> listOf(
                MathNode.DerivNode(
                    body = migrateRowJson(obj["body"], schemaVersion),
                    variable = migrateRowJson(obj["variable"], schemaVersion),
                ),
            )

            "limit" -> {
                val dirName = obj["direction"]?.jsonPrimitive?.content ?: "BOTH"
                val dir = runCatching { LimitDirection.valueOf(dirName) }.getOrDefault(LimitDirection.BOTH)
                listOf(
                    MathNode.LimitNode(
                        variable = migrateRowJson(obj["variable"], schemaVersion),
                        target = migrateRowJson(obj["target"], schemaVersion),
                        body = migrateRowJson(obj["body"], schemaVersion),
                        direction = dir,
                    ),
                )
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
                val ordered = if (schemaVersion < 2 && args.size == 2) listOf(args[1], args[0]) else args
                listOf(MathNode.FuncCall("log", ordered))
            }

            "choose" -> listOf(MathNode.Binom(BinomKind.CHOOSE, args.getOrElse(0) { RowNode() }, args.getOrElse(1) { RowNode() }))
            "permutation" -> listOf(MathNode.Binom(BinomKind.PERMUTATION, args.getOrElse(0) { RowNode() }, args.getOrElse(1) { RowNode() }))
            "factorial" -> wrapPowerBaseIfNeeded(args.getOrElse(0) { RowNode() }) + postfixToken("!")
            "deg" -> wrapPowerBaseIfNeeded(args.getOrElse(0) { RowNode() }) + postfixToken("°")
            "derivation_prime" -> wrapPowerBaseIfNeeded(args.getOrElse(0) { RowNode() }) + postfixToken("′")
            "derivation2_prime" -> wrapPowerBaseIfNeeded(args.getOrElse(0) { RowNode() }) + postfixToken("′") + postfixToken("′")
            "mat" -> AstCallBuilders.build("mat", args)
            else -> listOf(MathNode.FuncCall(name, args))
        }
    }

    private fun wrapPowerBaseIfNeeded(base: RowNode): List<MathNode> {
        if (base.isEmpty) return emptyList()
        if (base.size == 1 && base.children[0] is MathNode.Token) return base.children
        if (base.children.all { it is MathNode.Token && (it.kind == TokenKind.DIGIT || it.kind == TokenKind.DECIMAL) }) {
            return base.children
        }
        if (org.rustmath.editor.analysis.RowAnalyzer.analyze(base).isOuterMatchedPair(0, base.size)) {
            return base.children
        }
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
            // Remap fixed slot indices where v1/v2 differed (Sqrt 0->1, indefinite Integral 0->2/1->3, v1 log 0<->1).
            val remappedSlot = when (type) {
                "sqrt" -> 1
                "integral" -> {
                    val definite = legacyNode["lower"] is JsonObject && legacyNode["upper"] is JsonObject
                    if (!definite && slotIdx in 0..1) slotIdx + 2 else slotIdx
                }

                "func" -> {
                    val fn = legacyNode["name"]?.jsonPrimitive?.content
                    if (schemaVersion < 2 && fn == "log" && slotIdx in 0..1) 1 - slotIdx else slotIdx
                }

                "power", "parens" -> return Cursor(SlotPath(), migratedRoot.size)
                else -> slotIdx
            }
            mappedSteps.add(SlotStep(nodeIdx, remappedSlot))
            legacyRowObj = legacySlotJson(legacyNode, slotIdx)
        }
        val candidate = Cursor(SlotPath(mappedSteps), rawIdx)
        return if (TreeOps.rowAt(migratedRoot, candidate.path) != null) {
            TreeOps.clampCursor(migratedRoot, candidate)
        } else {
            Cursor(SlotPath(), migratedRoot.size)
        }
    }

    private fun legacySlotJson(nodeObj: JsonObject, slotIdx: Int): JsonObject? {
        val type = nodeObj["type"]?.jsonPrimitive?.content ?: return null
        return when (type) {
            "fraction" -> (if (slotIdx == 0) nodeObj["num"] else nodeObj["den"]) as? JsonObject
            "sqrt" -> nodeObj["radicand"] as? JsonObject
            "nth_root", "root" -> (if (slotIdx == 0) nodeObj["degree"] else nodeObj["radicand"]) as? JsonObject
            "abs" -> nodeObj["inner"] as? JsonObject
            "func" -> (nodeObj["args"] as? JsonArray)?.getOrNull(slotIdx) as? JsonObject
            "system" -> (nodeObj["rows"] as? JsonArray)?.getOrNull(slotIdx) as? JsonObject
            "deriv" -> (if (slotIdx == 0) nodeObj["variable"] else nodeObj["body"]) as? JsonObject
            "limit" -> when (slotIdx) {
                0 -> nodeObj["variable"]
                1 -> nodeObj["target"]
                else -> nodeObj["body"]
            } as? JsonObject

            "integral" -> {
                val definite = nodeObj["lower"] is JsonObject && nodeObj["upper"] is JsonObject
                when {
                    !definite && slotIdx == 0 -> nodeObj["body"]
                    !definite && slotIdx == 1 -> nodeObj["variable"]
                    definite && slotIdx == 0 -> nodeObj["lower"]
                    definite && slotIdx == 1 -> nodeObj["upper"]
                    definite && slotIdx == 2 -> nodeObj["body"]
                    else -> nodeObj["variable"]
                } as? JsonObject
            }

            else -> null
        }
    }
}
