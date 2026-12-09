package org.rustmath.state

import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.setValue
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
import org.rustmath.model.ActionHintDto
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

/** Application state; mutations run on the caller scope, solver work runs via [evaluate]. */
class RustMathController(
    private val scope: CoroutineScope,
    private val solver: SolverClient = NativeSolverClient,
    private val computeDispatcher: CoroutineDispatcher = Dispatchers.Default,
    private val storage: StateStorage = DefaultStateStorage,
    private val evaluate: suspend (SolveRequest) -> Pair<ParseResponse, SolveResponse?> = { request ->
        withContext(computeDispatcher) {
            val parsed = solver.parse(request.protocolInput)
            val solved = if (parsed.ok) {
                solver.solve(request)
            } else {
                SolveResponse(false, error = parsed.error ?: SolveErrorDto(ErrorCodeDto.PARSE_ERROR, "Parse error"))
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
    var stepDetailLevel by mutableStateOf(StepDetailLevel.STANDARD)
        private set
    val expandAllSubstepsByDefault: Boolean
        get() = stepDetailLevel == StepDetailLevel.DETAILED
    var mixedFractionsInAnswers by mutableStateOf(false)
        private set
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
    var isOpeningSteps by mutableStateOf(false)
        private set
    var enterErrorStatus by mutableStateOf<String?>(null)
        private set
    var enterShakeTick by mutableStateOf(0)
        private set
    var history by mutableStateOf<List<HistoryEntry>>(emptyList())
        private set

    private val modes = SolverModeController()

    val selectedTargetVar: String? get() = modes.selectedTargetVar
    val allowComplex: Boolean get() = modes.allowComplex
    val analysisMode: String? get() = modes.analysisMode
    val areaMode: Boolean get() = modes.areaMode
    val derivOrder: Int? get() = modes.derivOrder
    var selectedMethodIndex: Int
        get() = modes.selectedMethodIndex
        set(value) { modes.selectedMethodIndex = value }

    private val coordinator = LiveSolveCoordinator(
        scope = scope,
        evaluate = evaluate,
        isCurrent = ::isRequestCurrent,
        onSolvingChanged = { isSolving = it },
        onResult = ::applyEvalResult,
    )
    private var persistJob: Job? = null

    init {
        restorePersistedState()
    }

    val capabilities: ContextCapabilities
        get() = MathEditorEngine.capabilities(editorState)
    val bridgeVersion: String
        get() = solver.version()

    fun onHardwareKeyboardUsed() { keyboardCollapsedByHardware = true }

    fun toggleOnScreenKeyboard() {
        val wasCollapsed = keyboardCollapsedByHardware
        keyboardCollapsedByHardware = false
        keyboardVisible = if (wasCollapsed) true else !keyboardVisible
    }

    fun dispatch(command: EditorCommand) {
        val previousRoot = editorState.root
        editorState = MathEditorEngine.reduce(editorState, command)
        if (editorState.root == previousRoot) return
        resetSolverModes()
        scheduleEvaluation()
        schedulePersist()
    }

    fun selectTargetVariable(variable: String) {
        if (isLiveSolveStale) return
        isOpeningSteps = false
        modes.selectTarget(variable)
        scheduleEvaluation(debounceMs = 0L)
    }

    fun updateLocale(newLocale: LocaleDto) {
        if (locale == newLocale) return
        isOpeningSteps = false
        locale = newLocale
        scheduleEvaluation(debounceMs = 0L, previewOnly = activeScreen != ActiveScreen.STEPS)
        schedulePersist()
    }

    fun applyActionHint(hint: ActionHintDto) {
        isOpeningSteps = false
        modes.applyPatch(hint.patch)
        scheduleEvaluation(debounceMs = 0L, previewOnly = activeScreen != ActiveScreen.STEPS)
    }

    fun updateThemeMode(mode: ThemeMode) { themeMode = mode; schedulePersist() }
    fun updateUseDynamicColor(enabled: Boolean) { useDynamicColor = enabled; schedulePersist() }
    fun updateExpandAllSubstepsByDefault(enabled: Boolean) {
        updateStepDetailLevel(if (enabled) StepDetailLevel.DETAILED else StepDetailLevel.STANDARD)
    }
    fun updateStepDetailLevel(level: StepDetailLevel) {
        if (stepDetailLevel == level) return
        stepDetailLevel = level
        schedulePersist()
    }
    fun updateMixedFractionsInAnswers(enabled: Boolean) {
        if (mixedFractionsInAnswers == enabled) return
        mixedFractionsInAnswers = enabled
        scheduleEvaluation(debounceMs = 0L, previewOnly = activeScreen != ActiveScreen.STEPS)
        schedulePersist()
    }

    fun loadExample(example: ExampleItem) {
        val parsed = TextToAstParser.parse(example.protocol)
        resetSolverModes(example.targetVar)
        editorState = MathEditorEngine.reduce(editorState, EditorCommand.LoadAst(parsed))
        activeScreen = ActiveScreen.INPUT
        scheduleEvaluation(debounceMs = 0L)
        schedulePersist()
    }

    fun loadHistoryEntry(entry: HistoryEntry) {
        resetSolverModes()
        editorState = MathEditorEngine.reduce(editorState, EditorCommand.LoadAst(entry.root))
        activeScreen = ActiveScreen.INPUT
        scheduleEvaluation(debounceMs = 0L)
        schedulePersist()
    }

    /** Loads a solver-originated protocol back into the editor and re-solves from scratch. */
    fun openInEditor(protocol: String) {
        val trimmed = protocol.trim()
        if (trimmed.isEmpty()) return
        val parsed = runCatching { TextToAstParser.parse(trimmed) }.getOrNull() ?: return
        resetSolverModes()
        editorState = MathEditorEngine.reduce(editorState, EditorCommand.LoadAst(parsed))
        activeScreen = ActiveScreen.INPUT
        scheduleEvaluation(debounceMs = 0L)
        schedulePersist()
    }

    fun clearHistory() { history = emptyList(); schedulePersist() }

    fun onEnterPressed() {
        val current = validation
        if (current is InputValidation.Incomplete && current.firstEmptySlot != null) {
            jumpToFirstEmptySlot()
            return
        }
        val resp = liveSolve
        when {
            resp != null && !resp.ok && !isLiveSolveStale -> {
                enterErrorStatus = resp.error?.message
                enterShakeTick++
            }
            current is InputValidation.Ready -> openSteps()
            current is InputValidation.Incomplete -> enterShakeTick++
        }
    }

    fun openSteps() {
        val current = ProtocolSerializer.validate(editorState.root)
        if (current !is InputValidation.Ready) return
        val resp = liveSolve
        if (resp != null && resp.ok && !isLiveSolveStale && !resp.isPreview) {
            enterSteps(resp)
            return
        }
        val key = modes.buildKey(current.protocol, locale, mixedFractionsInAnswers)
        val cached = coordinator.lookupFullCache(key)
        if (cached != null) {
            liveSolve = cached
            isLiveSolveStale = false
            coordinator.liveSolveKey = key
            enterSteps(cached)
            return
        }
        isOpeningSteps = true
        coordinator.cancelDebounce()
        coordinator.enqueue(modes.buildRequest(current.protocol, locale, previewOnly = false, mixedAnswers = mixedFractionsInAnswers))
    }

    fun closeSteps() { isOpeningSteps = false; activeScreen = ActiveScreen.INPUT }

    fun jumpToFirstEmptySlot() {
        val current = validation
        if (current is InputValidation.Incomplete && current.firstEmptySlot != null) {
            dispatch(EditorCommand.TapSlot(current.firstEmptySlot, current.firstEmptyIndex))
        }
    }

    private fun enterSteps(response: SolveResponse) {
        enterErrorStatus = null
        recordHistory(response)
        selectedMethodIndex = 0
        activeScreen = ActiveScreen.STEPS
    }

    private fun resetSolverModes(targetVar: String? = null) {
        modes.reset(targetVar)
        isOpeningSteps = false
        enterErrorStatus = null
    }

    private fun recordHistory(response: SolveResponse) {
        val proto = ProtocolSerializer.serialize(editorState.root)
        if (proto.isBlank()) return
        val entry = HistoryEntry(
            protocol = proto,
            answer = response.answer,
            methodLabel = response.methodLabel,
            root = editorState.root,
            answerSpans = response.answerSpans,
        )
        history = (listOf(entry) + history.filterNot { it.protocol == proto }).take(30)
        schedulePersist()
    }

    private fun scheduleEvaluation(debounceMs: Long = 250L, previewOnly: Boolean = true) {
        val current = ProtocolSerializer.validate(editorState.root)
        validation = current
        coordinator.cancelDebounce()
        coordinator.cancelQueued()
        isLiveSolveStale = liveSolve != null
        when (current) {
            is InputValidation.Empty -> {
                liveParse = null; liveSolve = null; coordinator.liveSolveKey = null
                isLiveSolveStale = false; isSolving = false
            }
            is InputValidation.Ready -> coordinator.schedule(
                modes.buildRequest(current.protocol, locale, previewOnly, mixedAnswers = mixedFractionsInAnswers),
                debounceMs,
            )
            else -> isSolving = false
        }
    }

    private fun isRequestCurrent(request: SolveRequest): Boolean {
        val latest = ProtocolSerializer.validate(editorState.root)
        return latest is InputValidation.Ready &&
            request.toKey() == modes.buildKey(latest.protocol, locale, mixedFractionsInAnswers)
    }

    private fun applyEvalResult(request: SolveRequest, parsed: ParseResponse, solved: SolveResponse?) {
        val completedKey = request.toKey()
        val previewWouldDowngrade = solved != null && solved.isPreview &&
            liveSolve?.isPreview == false && coordinator.liveSolveKey == completedKey
        if (!previewWouldDowngrade) {
            liveParse = parsed
            liveSolve = solved
            coordinator.liveSolveKey = completedKey
        }
        isLiveSolveStale = false
        if (solved != null && solved.ok && !solved.isPreview) {
            coordinator.storeFullCache(completedKey, solved)
        }
        if (isOpeningSteps && solved != null && solved.ok && !solved.isPreview) {
            isOpeningSteps = false
            enterSteps(solved)
        } else if (isOpeningSteps && (solved == null || !solved.ok)) {
            isOpeningSteps = false
            coordinator.cancelQueued()
            enterErrorStatus = solved?.error?.message
            enterShakeTick++
        }
    }

    private fun schedulePersist() {
        persistJob?.cancel()
        persistJob = scope.launch(computeDispatcher) {
            delay(250L)
            val payload = PersistedAppState(
                snapshot = editorState.snapshot(), locale = locale, themeMode = themeMode,
                useDynamicColor = useDynamicColor, history = history,
                expandAllSubstepsByDefault = expandAllSubstepsByDefault,
                stepDetailLevel = stepDetailLevel,
                mixedFractionsInAnswers = mixedFractionsInAnswers,
            )
            runCatching { storage.writeText(STORAGE_KEY, AppStateCodec.encode(payload)) }
        }
    }

    private fun restorePersistedState() {
        val raw = storage.readText(STORAGE_KEY) ?: return
        val restored = when (val result = AppStateCodec.decode(raw)) {
            is AppStateDecodeResult.Ok -> result.state
            else -> {
                // Fail-closed: preserve the unreadable or newer-schema blob before starting clean.
                runCatching { storage.writeText(BACKUP_STORAGE_KEY, raw) }
                return
            }
        }
        locale = restored.locale
        themeMode = restored.themeMode
        useDynamicColor = restored.useDynamicColor
        stepDetailLevel = restored.effectiveDetailLevel()
        mixedFractionsInAnswers = restored.mixedFractionsInAnswers
        history = restored.history
        editorState = EditorState.fromSnapshot(restored.snapshot)
        if (!editorState.isEmpty) {
            resetSolverModes()
            scheduleEvaluation(debounceMs = 0L)
        }
    }

    companion object {
        internal const val STORAGE_KEY = "app_state_v1"
        internal const val BACKUP_STORAGE_KEY = "app_state_v1.bak"
    }
}
