package org.rustmath.state

import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.setValue
import kotlinx.coroutines.CancellationException
import kotlinx.coroutines.CoroutineDispatcher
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
import org.rustmath.editor.model.MathNode
import org.rustmath.editor.model.RowNode
import org.rustmath.model.ErrorCodeDto
import org.rustmath.model.LocaleDto
import org.rustmath.model.ParseResponse
import org.rustmath.model.SolveErrorDto
import org.rustmath.model.SolveRequest
import org.rustmath.model.SolveResponse
import org.rustmath.model.SolverJson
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
)

@Serializable
private data class PersistedAppState(
    val schemaVersion: Int = 1,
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

/**
 * Application state controller. All state mutations and `scope` coroutines are expected to execute
 * on the UI/Main dispatcher, while native solver work runs via [evaluate].
 */
class RustMathController(
    private val scope: CoroutineScope,
    private val solver: SolverClient = NativeSolverClient,
    private val computeDispatcher: CoroutineDispatcher = Dispatchers.Default,
    private val storage: StateStorage = DefaultStateStorage,
    private val evaluate: suspend (String, String?, LocaleDto) -> Pair<ParseResponse, SolveResponse?> = { proto, targetVar, loc ->
        withContext(computeDispatcher) {
            val parsed = solver.parse(proto)
            val solved = if (parsed.ok) {
                solver.solve(
                    SolveRequest(
                        protocolInput = proto,
                        targetVar = targetVar,
                        locale = loc,
                    ),
                )
            } else {
                SolveResponse(
                    ok = false,
                    error = parsed.error ?: SolveErrorDto(
                        code = ErrorCodeDto.PARSE_ERROR,
                        message = "Parse error",
                    ),
                )
            }
            parsed to solved
        }
    },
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
    var isLiveSolveStale by mutableStateOf(false)
        private set
    var isSolving by mutableStateOf(false)
        private set
    var enterErrorStatus by mutableStateOf<String?>(null)
        private set
    var enterShakeTick by mutableStateOf(0)
        private set

    var history by mutableStateOf<List<HistoryEntry>>(emptyList())
        private set

    private data class PendingEval(
        val proto: String,
        val targetVar: String?,
        val locale: LocaleDto,
    )

    private var debounceJob: Job? = null
    private var inFlightJob: Job? = null
    private var inFlightEval: PendingEval? = null
    private var queuedEval: PendingEval? = null
    private var pendingOpenSteps: Boolean = false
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
            pendingOpenSteps = false
            enterErrorStatus = null
            selectedTargetVar = null
            selectedMethodIndex = 0
            scheduleEvaluation()
            schedulePersist()
        }
    }

    fun selectTargetVariable(variable: String) {
        if (isLiveSolveStale) return
        pendingOpenSteps = false
        selectedTargetVar = variable
        selectedMethodIndex = 0
        scheduleEvaluation(debounceMs = 0L)
    }

    fun updateLocale(newLocale: LocaleDto) {
        if (locale == newLocale) return
        pendingOpenSteps = false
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

    fun onEnterPressed() {
        if (validation is InputValidation.Incomplete && (validation as InputValidation.Incomplete).firstEmptySlot != null) {
            jumpToFirstEmptySlot()
            return
        }
        val resp = liveSolve
        if (resp != null && !resp.ok && !isLiveSolveStale) {
            enterErrorStatus = resp.error?.message
            enterShakeTick++
            return
        }
        if (validation is InputValidation.Ready) {
            openSteps()
        } else if (validation is InputValidation.Incomplete) {
            enterShakeTick++
        }
    }

    fun openSteps() {
        val resp = liveSolve
        if (resp != null && resp.ok && !isLiveSolveStale) {
            pendingOpenSteps = false
            recordHistory(resp)
            selectedMethodIndex = 0
            activeScreen = ActiveScreen.STEPS
            return
        }
        val current = ProtocolSerializer.validate(editorState.root)
        if (current is InputValidation.Ready) {
            val request = PendingEval(current.protocol, selectedTargetVar, locale)
            debounceJob?.cancel()
            pendingOpenSteps = true
            // If the exact same request is already in flight, wait for it instead of queuing a duplicate.
            if (inFlightJob?.isActive == true && request == inFlightEval) return
            enqueueSingleFlight(request)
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

    private fun scheduleEvaluation(debounceMs: Long = 250L) {
        val currentRoot = editorState.root
        val currentValidation = ProtocolSerializer.validate(currentRoot)
        validation = currentValidation
        debounceJob?.cancel()
        // Drop any obsolete queued evaluation before scheduling a newer edit.
        queuedEval = null

        if (currentValidation is InputValidation.Empty) {
            liveParse = null
            liveSolve = null
            isLiveSolveStale = false
            isSolving = false
            return
        }

        if (currentValidation !is InputValidation.Ready) {
            // Keep the last valid result softly dimmed while typing incomplete slots to avoid flicker.
            isLiveSolveStale = liveSolve != null
            isSolving = false
            return
        }

        val request = PendingEval(
            proto = currentValidation.protocol,
            targetVar = selectedTargetVar,
            locale = locale,
        )
        isLiveSolveStale = liveSolve != null

        debounceJob = scope.launch {
            if (debounceMs > 0L) delay(debounceMs)
            enqueueSingleFlight(request)
        }
    }

    private fun isRequestCurrent(req: PendingEval): Boolean {
        val latest = ProtocolSerializer.validate(editorState.root)
        return latest is InputValidation.Ready &&
            latest.protocol == req.proto &&
            selectedTargetVar == req.targetVar &&
            locale == req.locale
    }

    private fun enqueueSingleFlight(request: PendingEval) {
        if (inFlightJob?.isActive == true && request == inFlightEval) {
            queuedEval = null
            return
        }
        queuedEval = request
        if (inFlightJob?.isActive == true) return
        inFlightJob = scope.launch {
            try {
                while (true) {
                    val next = queuedEval ?: break
                    queuedEval = null
                    if (!isRequestCurrent(next)) continue
                    inFlightEval = next
                    isSolving = true
                    val (parsed, solved) = try {
                        evaluate(next.proto, next.targetVar, next.locale)
                    } catch (ce: CancellationException) {
                        throw ce
                    } catch (err: Throwable) {
                        val msg = err.message ?: "Solver invocation failed"
                        ParseResponse(ok = false, error = SolveErrorDto(ErrorCodeDto.INTERNAL_RENDER_ERROR, msg)) to
                            SolveResponse(ok = false, error = SolveErrorDto(ErrorCodeDto.INTERNAL_RENDER_ERROR, msg))
                    } finally {
                        inFlightEval = null
                    }
                    if (isRequestCurrent(next)) {
                        liveParse = parsed
                        liveSolve = solved
                        isLiveSolveStale = false
                        if (pendingOpenSteps && solved != null && solved.ok) {
                            pendingOpenSteps = false
                            enterErrorStatus = null
                            recordHistory(solved)
                            selectedMethodIndex = 0
                            activeScreen = ActiveScreen.STEPS
                        } else if (pendingOpenSteps) {
                            pendingOpenSteps = false
                            enterErrorStatus = solved?.error?.message
                            enterShakeTick++
                        }
                    }
                }
            } finally {
                inFlightEval = null
                isSolving = false
            }
        }
    }

    private fun schedulePersist() {
        persistJob?.cancel()
        persistJob = scope.launch(computeDispatcher) {
            delay(250L)
            val payload = PersistedAppState(
                schemaVersion = CURRENT_SCHEMA_VERSION,
                snapshot = editorState.snapshot(),
                locale = locale,
                themeMode = themeMode,
                useDynamicColor = useDynamicColor,
                history = history,
            )
            runCatching {
                storage.writeText(STORAGE_KEY, SolverJson.codec.encodeToString(payload))
            }
        }
    }

    private fun restorePersistedState() {
        val raw = storage.readText(STORAGE_KEY) ?: return
        val restored = runCatching { SolverJson.codec.decodeFromString<PersistedAppState>(raw) }.getOrNull() ?: return
        locale = restored.locale
        themeMode = restored.themeMode
        useDynamicColor = restored.useDynamicColor
        val needsV1Migration = restored.schemaVersion < CURRENT_SCHEMA_VERSION
        history = if (needsV1Migration) {
            restored.history.map { entry ->
                val migratedRoot = migrateV1LogSlots(entry.root)
                entry.copy(
                    root = migratedRoot,
                    protocol = ProtocolSerializer.serialize(migratedRoot),
                )
            }
        } else {
            restored.history
        }
        val migratedSnapshot = if (needsV1Migration) {
            restored.snapshot.copy(root = migrateV1LogSlots(restored.snapshot.root))
        } else {
            restored.snapshot
        }
        editorState = EditorState.fromSnapshot(migratedSnapshot)
        if (!editorState.isEmpty) {
            scheduleEvaluation(debounceMs = 0L)
        }
    }

    companion object {
        internal const val STORAGE_KEY = "app_state_v1"
        private const val CURRENT_SCHEMA_VERSION = 2

        internal fun migrateV1LogSlots(row: RowNode): RowNode = RowNode(
            row.children.map { child ->
                when (child) {
                    is MathNode.FuncCall -> {
                        val migratedArgs = child.args.map(::migrateV1LogSlots)
                        if (child.name == "log" && migratedArgs.size == 2) {
                            // v1 stored [arg, base]; v2 stores [base, arg] matching reading order.
                            child.copy(args = listOf(migratedArgs[1], migratedArgs[0]))
                        } else {
                            child.copy(args = migratedArgs)
                        }
                    }

                    else -> {
                        var current = child
                        for (s in 0 until current.slotCount) {
                            current = current.withSlot(s, migrateV1LogSlots(current.slotAt(s)))
                        }
                        current
                    }
                }
            },
        )
    }
}
