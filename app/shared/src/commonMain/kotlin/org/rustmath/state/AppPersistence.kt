package org.rustmath.state

import kotlinx.serialization.Serializable
import kotlinx.serialization.encodeToString
import kotlinx.serialization.json.JsonArray
import kotlinx.serialization.json.JsonObject
import kotlinx.serialization.json.JsonPrimitive
import kotlinx.serialization.json.booleanOrNull
import kotlinx.serialization.json.contentOrNull
import kotlinx.serialization.json.decodeFromJsonElement
import kotlinx.serialization.json.intOrNull
import kotlinx.serialization.json.jsonObject
import kotlinx.serialization.json.jsonPrimitive
import org.rustmath.editor.io.AstV1Migrator
import org.rustmath.editor.io.ProtocolSerializer
import org.rustmath.editor.model.EditorSnapshot
import org.rustmath.editor.model.RowNode
import org.rustmath.model.LocaleDto
import org.rustmath.model.SolverJson
import org.rustmath.model.TextSpanDto
import org.rustmath.ui.i18n.EditorText
import org.rustmath.ui.theme.ThemeMode

interface StateStorage {
    fun readText(key: String): String?
    fun writeText(key: String, value: String)
}

object DefaultStateStorage : StateStorage {
    override fun readText(key: String): String? = LocalStorage.readText(key)
    override fun writeText(key: String, value: String) = LocalStorage.writeText(key, value)
}

@Serializable
data class HistoryEntry(
    val protocol: String,
    val answer: String,
    val methodLabel: String,
    val root: RowNode,
    val answerSpans: List<TextSpanDto> = emptyList(),
)

@Serializable
enum class StepDetailLevel {
    BRIEF,
    STANDARD,
    DETAILED,
}

@Serializable
internal data class PersistedAppState(
    val schemaVersion: Int = CURRENT_SCHEMA_VERSION,
    val snapshot: EditorSnapshot = EditorSnapshot(),
    val locale: LocaleDto? = null,
    val themeMode: ThemeMode = ThemeMode.SYSTEM,
    val useDynamicColor: Boolean = false,
    val expandAllSubstepsByDefault: Boolean = false,
    val stepDetailLevel: StepDetailLevel? = null,
    val mixedFractionsInAnswers: Boolean = false,
    val history: List<HistoryEntry> = emptyList(),
    val reduceMotion: Boolean = false,
) {
    fun effectiveDetailLevel(): StepDetailLevel =
        stepDetailLevel ?: if (expandAllSubstepsByDefault) StepDetailLevel.DETAILED else StepDetailLevel.STANDARD
}

data class ExampleItem(
    val title: (LocaleDto) -> String,
    val protocol: String,
    val targetVar: String? = null,
)

object BuiltinExamples {
    val all: List<ExampleItem> = listOf(
        ExampleItem(
            title = EditorText.QUADRATIC::get,
            protocol = "{x^2-5x+6=0}",
        ),
        ExampleItem(
            title = EditorText.CUBE_ROOT::get,
            protocol = "{frac({root({3},{frac({16},{2})})},{2})}",
        ),
        ExampleItem(
            title = EditorText.LINEAR_SYSTEM::get,
            protocol = "{system({=({x+y+z},{6})},{=({x-y},{0})},{=({y-z},{0})})}",
        ),
        ExampleItem(
            title = EditorText.PARAMETRIC::get,
            protocol = "{x^2>a}",
            targetVar = null,
        ),
        ExampleItem(
            title = EditorText.RADICAL::get,
            protocol = "{root({4},{x})=2}",
        ),
        ExampleItem(
            title = EditorText.SIGN_CHART::get,
            protocol = "{x^2-5x+6<0}",
        ),
        ExampleItem(
            title = EditorText.CUBIC::get,
            protocol = "{x^3-1=0}",
        ),
        ExampleItem(
            title = EditorText.ADD_FRACTIONS::get,
            protocol = "{frac({2},{3})+frac({5},{6})}",
        ),
        ExampleItem(
            title = EditorText.MIXED_NUMBERS::get,
            protocol = "{mfrac({2},{1},{3})+frac({1},{6})}",
        ),
    )
}

internal const val CURRENT_SCHEMA_VERSION = 7

internal sealed interface AppStateDecodeResult {
    data class Ok(val state: PersistedAppState) : AppStateDecodeResult
    data class NewerVersion(val foundVersion: Int) : AppStateDecodeResult
    data object Corrupt : AppStateDecodeResult
}

internal object AppStateCodec {
    fun encode(state: PersistedAppState): String = SolverJson.codec.encodeToString(state)

    fun decode(raw: String): AppStateDecodeResult {
        val json = runCatching { SolverJson.codec.parseToJsonElement(raw).jsonObject }.getOrNull()
            ?: return AppStateDecodeResult.Corrupt
        val schemaVersion = json["schemaVersion"]?.jsonPrimitive?.intOrNull ?: 1
        if (schemaVersion > CURRENT_SCHEMA_VERSION) {
            return AppStateDecodeResult.NewerVersion(schemaVersion)
        }
        val restoredLocale = (json["locale"] as? JsonPrimitive)?.contentOrNull?.let { LocaleDto.fromTag(it) }
        if (schemaVersion in 4..CURRENT_SCHEMA_VERSION) {
            // A noncanonical locale must not discard the editor snapshot and history.
            val decoded = runCatching {
                SolverJson.codec.decodeFromJsonElement<PersistedAppState>(JsonObject(json - "locale"))
            }.getOrNull()
                ?: return AppStateDecodeResult.Corrupt
            return AppStateDecodeResult.Ok(decoded.copy(schemaVersion = CURRENT_SCHEMA_VERSION, locale = restoredLocale))
        }
        val restoredTheme = json["themeMode"]?.jsonPrimitive?.content
            ?.let { runCatching { ThemeMode.valueOf(it) }.getOrNull() }
            ?: ThemeMode.SYSTEM
        val restoredDynamic = json["useDynamicColor"]?.jsonPrimitive?.booleanOrNull ?: false
        val migratedSnapshot = AstV1Migrator.migrateSnapshotJson(json["snapshot"], schemaVersion)
        val migratedHistory = (json["history"] as? JsonArray)?.mapNotNull { elem ->
            val obj = elem as? JsonObject ?: return@mapNotNull null
            val proto = obj["protocol"]?.jsonPrimitive?.content ?: ""
            val migratedRoot = AstV1Migrator.migrateHistoryRoot(proto, obj["root"], schemaVersion)
            HistoryEntry(
                protocol = ProtocolSerializer.serialize(migratedRoot).ifBlank { proto },
                answer = obj["answer"]?.jsonPrimitive?.content ?: "",
                methodLabel = obj["methodLabel"]?.jsonPrimitive?.content ?: "",
                root = migratedRoot,
            )
        } ?: emptyList()
        return AppStateDecodeResult.Ok(
            PersistedAppState(
                schemaVersion = CURRENT_SCHEMA_VERSION,
                snapshot = migratedSnapshot,
                locale = restoredLocale,
                themeMode = restoredTheme,
                useDynamicColor = restoredDynamic,
                history = migratedHistory,
            ),
        )
    }
}
