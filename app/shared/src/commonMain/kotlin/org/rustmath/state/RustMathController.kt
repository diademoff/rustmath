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
import org.rustmath.editor.model.RowNode
import org.rustmath.model.ActionHintDto
import org.rustmath.model.ErrorCodeDto
import org.rustmath.model.LocaleDto
import org.rustmath.editor.io.LatexBoundaries
import org.rustmath.model.ParseResponse
import org.rustmath.model.SolveRequest
import org.rustmath.model.SolveResponse
import org.rustmath.ui.i18n.EditorText
import org.rustmath.ui.i18n.currentSystemLocale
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
    private val systemLocale: LocaleDto = currentSystemLocale(),
    private val evaluate: suspend (SolveRequest) -> Pair<ParseResponse, SolveResponse?> = { request ->
        withContext(computeDispatcher) {
            val solved = solver.solve(request)
            val error = solved.error?.takeIf { it.code == ErrorCodeDto.PARSE_ERROR }
            ParseResponse(ok = error == null, nodeKind = solved.inputKind, error = error) to solved
        }
    },
) {
    private var interaction by mutableStateOf(InteractionState())
    private fun transition(event: Interaction) { interaction = interaction.reduce(event) }
    val editorState get() = interaction.editor
    internal val panel get() = interaction.panel
    internal fun showPanel(panel: Panel) = transition(Interaction.Show(panel))
    internal fun dismissPanel(panel: Panel) = transition(Interaction.Dismiss(panel))
    var activeTab by mutableStateOf(KeyboardTab.MAIN)
    var keyboardVisible by mutableStateOf(true)
    var keyboardCollapsedByHardware by mutableStateOf(false)
    val activeScreen get() = interaction.screen
    var languageOverride by mutableStateOf<LocaleDto?>(null)
        private set
    val locale get() = languageOverride ?: systemLocale
    var themeMode by mutableStateOf(ThemeMode.SYSTEM)
        private set
    var useDynamicColor by mutableStateOf(false)
        private set
    var reduceMotion by mutableStateOf(false)
        private set
    var stepDetailLevel by mutableStateOf(StepDetailLevel.STANDARD)
        private set
    val expandAllSubstepsByDefault: Boolean
        get() = stepDetailLevel == StepDetailLevel.DETAILED
    var mixedFractionsInAnswers by mutableStateOf(false)
        private set
    var validation by mutableStateOf<InputValidation>(InputValidation.Empty)
        private set
    val liveParse get() = interaction.parsed
    val liveSolve get() = interaction.solved
    val isLiveSolveStale get() = interaction.stale
    var isSolving by mutableStateOf(false)
        private set
    val isOpeningSteps get() = interaction.opening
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
        get() = interaction.method
        set(value) { transition(Interaction.SelectMethod(value)) }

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
        transition(Interaction.Edit(command))
        if (editorState.root == previousRoot && command !is EditorCommand.LoadAst) {
            if (command is EditorCommand.PasteText && command.text.isNotBlank()) {
                enterErrorStatus = (LatexBoundaries.pasteHint(command.text) ?: EditorText.ARGUMENTS)[locale]
                enterShakeTick++
            }
            return
        }
        resetSolverModes()
        scheduleEvaluation()
        schedulePersist()
    }

    fun selectTargetVariable(variable: String) {
        if (isLiveSolveStale) return
        modes.selectTarget(variable)
        scheduleEvaluation(debounceMs = 0L)
    }

    fun updateLocale(newLocale: LocaleDto?) {
        if (languageOverride == newLocale) return
        languageOverride = newLocale
        enterErrorStatus = null
        scheduleEvaluation(debounceMs = 0L, previewOnly = activeScreen != ActiveScreen.STEPS)
        schedulePersist()
    }

    fun applyActionHint(hint: ActionHintDto) {
        modes.applyPatch(hint.patch)
        scheduleEvaluation(debounceMs = 0L, previewOnly = activeScreen != ActiveScreen.STEPS)
    }

    fun updateThemeMode(mode: ThemeMode) { themeMode = mode; schedulePersist() }
    fun updateUseDynamicColor(enabled: Boolean) { useDynamicColor = enabled; schedulePersist() }
    fun updateReduceMotion(enabled: Boolean) { reduceMotion = enabled; schedulePersist() }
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

    fun loadExample(example: ExampleItem) = loadRoot(TextToAstParser.parse(example.protocol), example.targetVar)

    fun loadHistoryEntry(entry: HistoryEntry) = loadRoot(entry.root)

    private fun loadRoot(root: RowNode, targetVar: String? = null) {
        resetSolverModes(targetVar)
        transition(Interaction.Edit(EditorCommand.LoadAst(root)))
        scheduleEvaluation(debounceMs = 0L)
        schedulePersist()
    }

    /** Loads a solver-originated protocol back into the editor and re-solves from scratch. */
    fun openInEditor(protocol: String) {
        val trimmed = protocol.trim()
        if (trimmed.isEmpty()) return
        val parsed = runCatching { TextToAstParser.parse(trimmed) }.getOrNull() ?: return
        loadRoot(parsed)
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
        val key = interaction.expected ?: return
        transition(Interaction.OpenSteps)
        if (!isOpeningSteps) {
            liveSolve?.let(::recordSteps)
            return
        }
        val cached = coordinator.lookupFullCache(key)
        if (cached != null) {
            applyEvalResult(key, ParseResponse(ok = true, nodeKind = cached.inputKind), cached)
            return
        }
        coordinator.cancelDebounce()
        coordinator.enqueue(key)
    }

    fun closeSteps() = transition(Interaction.CloseSteps)

    fun jumpToFirstEmptySlot() {
        val current = validation
        if (current is InputValidation.Incomplete && current.firstEmptySlot != null) {
            dispatch(EditorCommand.TapSlot(current.firstEmptySlot, current.firstEmptyIndex))
        }
    }

    private fun recordSteps(response: SolveResponse) {
        enterErrorStatus = null
        recordHistory(response)
    }

    private fun resetSolverModes(targetVar: String? = null) {
        modes.reset(targetVar)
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
        history = (listOf(entry) + history.filterNot { it.root == entry.root }).take(30)
        schedulePersist()
    }

    private fun scheduleEvaluation(debounceMs: Long = 250L, previewOnly: Boolean = true) {
        val current = ProtocolSerializer.validate(editorState.root)
        validation = current
        coordinator.cancelDebounce()
        coordinator.cancelQueued()
        val request = (current as? InputValidation.Ready)?.let {
            modes.buildRequest(it, locale, previewOnly, mixedAnswers = mixedFractionsInAnswers)
        }
        transition(Interaction.Schedule(request?.toKey()))
        if (request != null) coordinator.schedule(request, debounceMs) else isSolving = false
    }

    private fun isRequestCurrent(request: SolveRequest): Boolean {
        return request.toKey() == interaction.expected
    }

    private fun applyEvalResult(request: SolveRequest, parsed: ParseResponse, solved: SolveResponse?) {
        val completedKey = request.toKey()
        val wasOpening = isOpeningSteps
        transition(Interaction.Result(completedKey, parsed, solved))
        if (solved != null && solved.ok && !solved.isPreview) {
            coordinator.storeFullCache(completedKey, solved)
        }
        if (wasOpening && solved != null && activeScreen == ActiveScreen.STEPS) {
            recordSteps(solved)
        } else if (wasOpening && (solved == null || !solved.ok)) {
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
                snapshot = editorState.snapshot(), locale = languageOverride, themeMode = themeMode,
                useDynamicColor = useDynamicColor, history = history,
                reduceMotion = reduceMotion,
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
        languageOverride = restored.locale
        themeMode = restored.themeMode
        useDynamicColor = restored.useDynamicColor
        reduceMotion = restored.reduceMotion
        stepDetailLevel = restored.effectiveDetailLevel()
        mixedFractionsInAnswers = restored.mixedFractionsInAnswers
        history = restored.history
        interaction = InteractionState(editor = EditorState.fromSnapshot(restored.snapshot))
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
