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
import org.rustmath.bridge.NativeSolverClient
import org.rustmath.bridge.SolverClient
import org.rustmath.editor.engine.EditorCommand
import org.rustmath.editor.engine.MathEditorEngine
import org.rustmath.editor.headless.KeyboardTab
import org.rustmath.editor.io.ProtocolSerializer
import org.rustmath.editor.io.TextToAstParser
import org.rustmath.editor.model.ContextCapabilities
import org.rustmath.editor.model.EditorState
import org.rustmath.editor.model.InputValidation
import org.rustmath.model.ErrorCodeDto
import org.rustmath.model.LocaleDto
import org.rustmath.model.ParseResponse
import org.rustmath.model.SolveErrorDto
import org.rustmath.model.SolveRequest
import org.rustmath.model.SolveResponse
import org.rustmath.ui.theme.ThemeMode

enum class ActiveScreen {
    INPUT,
    STEPS,
}

/**
 * Application state controller. All state mutations and `scope` coroutines execute on the
 * UI/Main dispatcher, while native solver work runs via [evaluate].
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
                solver.solve(SolveRequest(protocolInput = proto, targetVar = targetVar, locale = loc))
            } else {
                SolveResponse(
                    ok = false,
                    error = parsed.error ?: SolveErrorDto(ErrorCodeDto.PARSE_ERROR, "Parse error"),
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
    var keyboardCollapsedByHardware by mutableStateOf(false)
    var activeScreen by mutableStateOf(ActiveScreen.INPUT)

    var locale by mutableStateOf(LocaleDto.RU)
        private set
    var themeMode by mutableStateOf(ThemeMode.SYSTEM)
        private set
    var useDynamicColor by mutableStateOf(false)
        private set
    var expandAllSubstepsByDefault by mutableStateOf(false)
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

    fun onHardwareKeyboardUsed() {
        keyboardCollapsedByHardware = true
    }

    fun toggleOnScreenKeyboard() {
        if (keyboardCollapsedByHardware) {
            keyboardCollapsedByHardware = false
            keyboardVisible = true
        } else {
            keyboardVisible = !keyboardVisible
        }
    }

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

    fun updateExpandAllSubstepsByDefault(enabled: Boolean) {
        expandAllSubstepsByDefault = enabled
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
        val currentValidation = validation
        if (currentValidation is InputValidation.Incomplete && currentValidation.firstEmptySlot != null) {
            jumpToFirstEmptySlot()
            return
        }
        val resp = liveSolve
        if (resp != null && !resp.ok && !isLiveSolveStale) {
            enterErrorStatus = resp.error?.message
            enterShakeTick++
            return
        }
        if (currentValidation is InputValidation.Ready) {
            openSteps()
        } else if (currentValidation is InputValidation.Incomplete) {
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
            dispatch(EditorCommand.TapSlot(v.firstEmptySlot, v.firstEmptyIndex))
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
        val currentValidation = ProtocolSerializer.validate(editorState.root)
        validation = currentValidation
        debounceJob?.cancel()
        queuedEval = null

        if (currentValidation is InputValidation.Empty) {
            liveParse = null
            liveSolve = null
            isLiveSolveStale = false
            isSolving = false
            return
        }

        if (currentValidation !is InputValidation.Ready) {
            isLiveSolveStale = liveSolve != null
            isSolving = false
            return
        }

        val request = PendingEval(currentValidation.protocol, selectedTargetVar, locale)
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
                    val (parsed, solved) = runEvaluation(next)
                    inFlightEval = null
                    if (isRequestCurrent(next)) {
                        applyEvalResult(parsed, solved)
                    }
                }
            } finally {
                inFlightEval = null
                isSolving = false
            }
        }
    }

    private suspend fun runEvaluation(next: PendingEval): Pair<ParseResponse, SolveResponse?> = try {
        evaluate(next.proto, next.targetVar, next.locale)
    } catch (ce: CancellationException) {
        throw ce
    } catch (err: Throwable) {
        val msg = err.message ?: "Solver invocation failed"
        ParseResponse(ok = false, error = SolveErrorDto(ErrorCodeDto.INTERNAL_RENDER_ERROR, msg)) to
            SolveResponse(ok = false, error = SolveErrorDto(ErrorCodeDto.INTERNAL_RENDER_ERROR, msg))
    }

    private fun applyEvalResult(parsed: ParseResponse, solved: SolveResponse?) {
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
                expandAllSubstepsByDefault = expandAllSubstepsByDefault,
                history = history,
            )
            runCatching { storage.writeText(STORAGE_KEY, AppStateCodec.encode(payload)) }
        }
    }

    private fun restorePersistedState() {
        val raw = storage.readText(STORAGE_KEY) ?: return
        val restored = when (val result = AppStateCodec.decode(raw)) {
            is AppStateDecodeResult.Ok -> result.state
            is AppStateDecodeResult.NewerVersion, AppStateDecodeResult.Corrupt -> {
                // Fail-closed: preserve the unreadable or newer-schema blob before starting clean.
                runCatching { storage.writeText(BACKUP_STORAGE_KEY, raw) }
                return
            }
        }
        locale = restored.locale
        themeMode = restored.themeMode
        useDynamicColor = restored.useDynamicColor
        expandAllSubstepsByDefault = restored.expandAllSubstepsByDefault
        history = restored.history
        editorState = EditorState.fromSnapshot(restored.snapshot)
        if (!editorState.isEmpty) {
            scheduleEvaluation(debounceMs = 0L)
        }
    }

    companion object {
        internal const val STORAGE_KEY = "app_state_v1"
        internal const val BACKUP_STORAGE_KEY = "app_state_v1.bak"
    }
}
