package org.rustmath.ui.screens

import androidx.compose.material3.ExperimentalMaterial3Api
import androidx.compose.runtime.Composable
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.remember
import androidx.compose.runtime.setValue
import androidx.compose.ui.Modifier
import org.rustmath.model.SolveResponse
import org.rustmath.model.StepCardDto
import org.rustmath.state.Panel
import org.rustmath.state.StepDetailLevel
import org.rustmath.ui.PlatformBackHandler
import org.rustmath.ui.glass.LocalGlassTier
import org.rustmath.ui.glass.modalBackdropLayer
import org.rustmath.ui.i18n.UiStrings
import org.rustmath.ui.motion.ProvideBackgroundObscured
import org.rustmath.ui.motion.SheetTransitionTracker
import org.rustmath.ui.motion.rememberTrackedSheetState
import org.rustmath.ui.screens.steps.MAX_DRILLDOWN_DEPTH
import org.rustmath.ui.screens.steps.MethodOption
import org.rustmath.ui.screens.steps.MethodPickerSheet
import org.rustmath.ui.screens.steps.SlideOverOverlayHost
import org.rustmath.ui.screens.steps.SpineWalkState
import org.rustmath.ui.screens.steps.StepDrilldownOverlay
import org.rustmath.ui.screens.steps.StepDrilldownTarget
import org.rustmath.ui.screens.steps.StepSpineMapper
import org.rustmath.ui.screens.steps.buildMethodOptions

@Composable
internal fun StepsScreen(
    response: SolveResponse,
    selectedMethodIndex: Int,
    strings: UiStrings,
    onSelectMethod: (Int) -> Unit,
    onCopySolution: (String) -> Unit,
    onBack: () -> Unit,
    modifier: Modifier = Modifier,
    expandAllSubstepsByDefault: Boolean = false,
    stepDetailLevel: StepDetailLevel = if (expandAllSubstepsByDefault) StepDetailLevel.DETAILED else StepDetailLevel.STANDARD,
    @Suppress("UNUSED_PARAMETER") onStepDetailLevelChange: ((StepDetailLevel) -> Unit)? = null,
    onOpenInEditor: ((String) -> Unit)? = null,
    panel: Panel? = null,
    onShowPanel: (Panel) -> Unit = {},
    onDismissPanel: (Panel) -> Unit = {},
) {
    val methods = remember(response) { buildMethodOptions(response) }
    val safeIdx = selectedMethodIndex.coerceIn(0, methods.lastIndex.coerceAtLeast(0))
    val method = methods[safeIdx]
    val rows = remember(method, response.theoryCards) { StepSpineMapper.buildRows(method.steps, response.theoryCards) }
    val expandAll = expandAllSubstepsByDefault || stepDetailLevel == StepDetailLevel.DETAILED

    var walkState by remember(safeIdx, rows, expandAll) {
        mutableStateOf(SpineWalkState.initial(rows, expandAll))
    }
    var drilldownStack by remember(safeIdx) { mutableStateOf<List<StepDrilldownTarget>>(emptyList()) }
    val showPicker = panel == Panel.Methods
    val whyStep = (panel as? Panel.Why)?.step?.takeIf { hasSubstantiveWhy(it, response.theoryCards) }
    val openWhy: (StepCardDto) -> Unit = {
        if (hasSubstantiveWhy(it, response.theoryCards)) onShowPanel(Panel.Why(it))
    }
    val sheetTracker = remember { SheetTransitionTracker() }

    // System Back unwinds drill-down overlay -> active spotlighted step -> caller back navigation.
    PlatformBackHandler(enabled = true) {
        when {
            drilldownStack.isNotEmpty() -> drilldownStack = drilldownStack.dropLast(1)
            !expandAll && walkState.hasSpotlight() -> walkState = walkState.collapse()
            else -> onBack()
        }
    }

    StepsLayers(
        modifier, showPicker || whyStep != null, sheetTracker, drilldownStack, method, response, strings, openWhy,
        onPop = { drilldownStack = drilldownStack.dropLast(1) },
        onCloseAll = { drilldownStack = emptyList() },
        onPush = { if (drilldownStack.size < MAX_DRILLDOWN_DEPTH) drilldownStack = drilldownStack + it },
    ) {
        StepsContent(
            response, methods, safeIdx, rows, expandAll, strings, onBack, onOpenInEditor, onCopySolution,
            walk = { walkState }, onWalkChange = { walkState = it },
            onOpenPicker = { onShowPanel(Panel.Methods) }, openWhy = openWhy,
            onOpenDrilldown = { drilldownStack = listOf(it) },
        )
    }
    StepsSheets(
        showPicker, whyStep, methods, safeIdx, response, strings, sheetTracker, onSelectMethod, onDismissPanel,
    )
}

@Composable
private fun StepsLayers(
    modifier: Modifier,
    modalSheetOpen: Boolean,
    sheetTracker: SheetTransitionTracker,
    drilldownStack: List<StepDrilldownTarget>,
    method: MethodOption,
    response: SolveResponse,
    strings: UiStrings,
    openWhy: (StepCardDto) -> Unit,
    onPop: () -> Unit,
    onCloseAll: () -> Unit,
    onPush: (StepDrilldownTarget) -> Unit,
    background: @Composable () -> Unit,
) {
    val retainedDrilldown = remember { arrayOfNulls<StepDrilldownTarget>(1) }
    val glassTier = LocalGlassTier.current
    ProvideBackgroundObscured(obscured = modalSheetOpen) {
        SlideOverOverlayHost(
            overlayVisible = drilldownStack.isNotEmpty(),
            modifier = modifier.modalBackdropLayer(
                inTransition = { sheetTracker.inTransition() },
                blurActive = modalSheetOpen,
                tier = glassTier,
            ),
            background = background,
            overlay = {
                // Keep the last target mounted while the overlay slides out after the stack empties.
                drilldownStack.lastOrNull()?.let { retainedDrilldown[0] = it }
                retainedDrilldown[0]?.let { activeTarget ->
                    StepDrilldownOverlay(
                        target = activeTarget,
                        depth = drilldownStack.size.coerceAtLeast(1),
                        strings = strings,
                        onPop = onPop,
                        onCloseAll = onCloseAll,
                        onOpenWhy = openWhy,
                        onPushDrilldown = onPush,
                        branches = method.branches,
                        theoryCards = response.theoryCards,
                    )
                }
            },
        )
    }
}

@OptIn(ExperimentalMaterial3Api::class)
@Composable
private fun StepsSheets(
    showPicker: Boolean,
    whyStep: StepCardDto?,
    methods: List<MethodOption>,
    safeIdx: Int,
    response: SolveResponse,
    strings: UiStrings,
    sheetTracker: SheetTransitionTracker,
    onSelectMethod: (Int) -> Unit,
    onDismissPanel: (Panel) -> Unit,
) {
    if (showPicker) {
        MethodPickerSheet(
            methods = methods,
            selectedIndex = safeIdx,
            strings = strings,
            onSelect = { idx ->
                onSelectMethod(idx)
                onDismissPanel(Panel.Methods)
            },
            onDismiss = { onDismissPanel(Panel.Methods) },
            sheetState = rememberTrackedSheetState(sheetTracker),
        )
    }
    whyStep?.let {
        WhySheet(
            step = it,
            theoryCards = response.theoryCards,
            strings = strings,
            onDismiss = { onDismissPanel(Panel.Why(it)) },
            sheetState = rememberTrackedSheetState(sheetTracker, skipPartiallyExpanded = true),
        )
    }
}
