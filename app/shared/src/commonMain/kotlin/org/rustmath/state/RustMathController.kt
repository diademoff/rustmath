package org.rustmath.state

import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.setValue
import kotlinx.coroutines.CoroutineScope
import kotlinx.coroutines.Dispatchers
import kotlinx.coroutines.Job
import kotlinx.coroutines.delay
import kotlinx.coroutines.launch
import kotlinx.coroutines.withContext
import kotlinx.serialization.Serializable
import kotlinx.serialization.encodeToString
import org.rustmath.bridge.NativeSolverClient
import org.rustmath.bridge.SolverClient
import org.rustmath.editor.engine.EditorCommand
import org.rustmath.editor.engine.MathEditorEngine
import org.rustmath.editor.headless.KeyboardTab
import org.rustmath.editor.io.ProtocolSerializer
import org.rustmath.editor.io.TextToAstParser
import org.rustmath.editor.model.ContextCapabilities
import org.rustmath.editor.model.EditorSnapshot
import org.rustmath.editor.model.EditorState
import org.rustmath.editor.model.InputValidation
import org.rustmath.editor.model.RowNode
import org.rustmath.model.LocaleDto
import org.rustmath.model.ParseResponse
import org.rustmath.model.SolveRequest
import org.rustmath.model.SolveResponse
import org.rustmath.model.SolverJson
import org.rustmath.ui.theme.ThemeMode

@Serializable
data class HistoryEntry(
    val protocol: String,
    val answer: String,
    val methodLabel: String,
    val root: RowNode,
)

@Serializable
private data class PersistedAppState(
    val snapshot: EditorSnapshot = EditorSnapshot(),
    val locale: LocaleDto = LocaleDto.RU,
    val themeMode: ThemeMode = ThemeMode.SYSTEM,
    val useDynamicColor: Boolean = false,
    val history: List<HistoryEntry> = emptyList(),
)

data class ExampleItem(
    val titleRu: String,
    val titleEn: String,
    val protocol: String,
    val targetVar: String? = null,
)

object BuiltinExamples {
    val all: List<ExampleItem> = listOf(
        ExampleItem(
            titleRu = "Квадратное уравнение (2 способа)",
            titleEn = "Quadratic equation (2 methods)",
            protocol = "{x^2-5x+6=0}",
        ),
        ExampleItem(
            titleRu = "Трёхэтажная дробь с кубическим корнем",
            titleEn = "Three-story fraction with cube root",
            protocol = "{frac({root({3},{frac({16},{2})})},{2})}",
        ),
        ExampleItem(
            titleRu = "Система 3×3 (5 методов решения)",
            titleEn = "3×3 linear system (5 methods)",
            protocol = "{system({=({x+y+z},{6})},{=({x-y},{0})},{=({y-z},{0})})}",
        ),
        ExampleItem(
            titleRu = "Параметрическое неравенство",
            titleEn = "Parametric inequality",
            protocol = "{x^2>a}",
            targetVar = null, // Demonstrates NeedsAssumption variable picker!
        ),
        ExampleItem(
            titleRu = "Иррациональное уравнение (корень 4-й степени)",
            titleEn = "Radical equation (4th root)",
            protocol = "{root({4},{x})=2}",
        ),
        ExampleItem(
            titleRu = "Квадратное неравенство (метод интервалов)",
            titleEn = "Quadratic inequality (sign chart)",
            protocol = "{x^2-5x+6<0}",
        ),
        ExampleItem(
            titleRu = "Кубическое уравнение",
            titleEn = "Cubic equation",
            protocol = "{x^3-1=0}",
        ),
        ExampleItem(
            titleRu = "Сложение дробей",
            titleEn = "Fraction addition",
            protocol = "{frac({2},{3})+frac({5},{6})}",
        ),
    )
}

enum class ActiveScreen {
    INPUT,
    STEPS,
}

class RustMathController(
    private val scope: CoroutineScope,
    private val solver: SolverClient = NativeSolverClient,
) {
    var editorState by mutableStateOf(EditorState.EMPTY)
        private set

    var activeTab by mutableStateOf(KeyboardTab.MAIN)
    var keyboardVisible by mutableStateOf(true)
    var activeScreen by mutableStateOf(ActiveScreen.INPUT)

    var locale by mutableStateOf(LocaleDto.RU)
        private set
    var themeMode by mutableStateOf(ThemeMode.SYSTEM)
        private set
    var useDynamicColor by mutableStateOf(false)
        private set

    var selectedTargetVar by mutableStateOf<String?>(null)
        private set
    var selectedMethodIndex by mutableStateOf(0)

    var validation by mutableStateOf<InputValidation>(InputValidation.Empty)
        private set
    var liveParse by mutableStateOf<ParseResponse?>(null)
        private set
    var liveSolve by mutableStateOf<SolveResponse?>(null)
        private set
    var isSolving by mutableStateOf(false)
        private set

    var history by mutableStateOf<List<HistoryEntry>>(emptyList())
        private set

    private var solveJob: Job? = null
    private var persistJob: Job? = null

    init {
        restorePersistedState()
    }

    val capabilities: ContextCapabilities
        get() = MathEditorEngine.capabilities(editorState)

    val bridgeVersion: String
        get() = solver.version()

    fun dispatch(command: EditorCommand) {
        val previousRoot = editorState.root
        editorState = MathEditorEngine.reduce(editorState, command)
        if (editorState.root != previousRoot) {
            selectedTargetVar = null
            selectedMethodIndex = 0
            scheduleEvaluation()
            schedulePersist()
        }
    }

    fun selectTargetVariable(variable: String) {
        selectedTargetVar = variable
        selectedMethodIndex = 0
        scheduleEvaluation(debounceMs = 0L)
    }

    fun updateLocale(newLocale: LocaleDto) {
        if (locale == newLocale) return
        locale = newLocale
        scheduleEvaluation(debounceMs = 0L)
        schedulePersist()
    }

    fun updateThemeMode(mode: ThemeMode) {
        themeMode = mode
        schedulePersist()
    }

    fun updateUseDynamicColor(enabled: Boolean) {
        useDynamicColor = enabled
        schedulePersist()
    }

    fun loadExample(example: ExampleItem) {
        val parsed = TextToAstParser.parse(example.protocol)
        selectedTargetVar = example.targetVar
        selectedMethodIndex = 0
        editorState = MathEditorEngine.reduce(editorState, EditorCommand.LoadAst(parsed))
        activeScreen = ActiveScreen.INPUT
        scheduleEvaluation(debounceMs = 0L)
        schedulePersist()
    }

    fun loadHistoryEntry(entry: HistoryEntry) {
        selectedTargetVar = null
        selectedMethodIndex = 0
        editorState = MathEditorEngine.reduce(editorState, EditorCommand.LoadAst(entry.root))
        activeScreen = ActiveScreen.INPUT
        scheduleEvaluation(debounceMs = 0L)
        schedulePersist()
    }

    fun clearHistory() {
        history = emptyList()
        schedulePersist()
    }

    fun openSteps() {
        val resp = liveSolve
        if (resp != null && resp.ok) {
            recordHistory(resp)
            selectedMethodIndex = 0
            activeScreen = ActiveScreen.STEPS
        }
    }

    fun closeSteps() {
        activeScreen = ActiveScreen.INPUT
    }

    fun jumpToFirstEmptySlot() {
        val v = validation
        if (v is InputValidation.Incomplete && v.firstEmptySlot != null) {
            dispatch(EditorCommand.TapSlot(v.firstEmptySlot, 0))
        }
    }

    private fun recordHistory(response: SolveResponse) {
        val proto = ProtocolSerializer.serialize(editorState.root)
        if (proto.isBlank()) return
        val entry = HistoryEntry(
            protocol = proto,
            answer = response.answer,
            methodLabel = response.methodLabel,
            root = editorState.root,
        )
        history = (listOf(entry) + history.filterNot { it.protocol == proto }).take(30)
        schedulePersist()
    }

    private fun scheduleEvaluation(debounceMs: Long = 45L) {
        val currentRoot = editorState.root
        val currentValidation = ProtocolSerializer.validate(currentRoot)
        validation = currentValidation
        solveJob?.cancel()

        if (currentValidation !is InputValidation.Ready) {
            liveParse = null
            liveSolve = null
            isSolving = false
            return
        }

        val proto = currentValidation.protocol
        val targetVar = selectedTargetVar
        val loc = locale

        solveJob = scope.launch {
            if (debounceMs > 0L) delay(debounceMs)
            isSolving = true
            val (parsed, solved) = withContext(Dispatchers.Default) {
                val p = solver.parse(proto)
                val s = if (p.ok) {
                    solver.solve(
                        SolveRequest(
                            protocolInput = proto,
                            targetVar = targetVar,
                            locale = loc,
                        ),
                    )
                } else {
                    null
                }
                p to s
            }
            liveParse = parsed
            liveSolve = solved
            isSolving = false
        }
    }

    private fun schedulePersist() {
        persistJob?.cancel()
        persistJob = scope.launch(Dispatchers.Default) {
            delay(250L)
            val payload = PersistedAppState(
                snapshot = editorState.snapshot(),
                locale = locale,
                themeMode = themeMode,
                useDynamicColor = useDynamicColor,
                history = history,
            )
            runCatching {
                LocalStorage.writeText(STORAGE_KEY, SolverJson.codec.encodeToString(payload))
            }
        }
    }

    private fun restorePersistedState() {
        val raw = LocalStorage.readText(STORAGE_KEY) ?: return
        val restored = runCatching { SolverJson.codec.decodeFromString<PersistedAppState>(raw) }.getOrNull() ?: return
        locale = restored.locale
        themeMode = restored.themeMode
        useDynamicColor = restored.useDynamicColor
        history = restored.history
        editorState = EditorState.fromSnapshot(restored.snapshot)
        if (!editorState.isEmpty) {
            scheduleEvaluation(debounceMs = 0L)
        }
    }

    companion object {
        private const val STORAGE_KEY = "app_state_v1"
    }
}
