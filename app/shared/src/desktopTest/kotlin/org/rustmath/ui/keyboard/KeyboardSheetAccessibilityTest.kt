package org.rustmath.ui.keyboard

import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.setValue
import androidx.compose.runtime.snapshots.Snapshot
import androidx.compose.ui.InternalComposeUiApi
import androidx.compose.ui.graphics.Canvas
import androidx.compose.ui.graphics.ImageBitmap
import androidx.compose.ui.platform.PlatformContext
import androidx.compose.ui.scene.CanvasLayersComposeScene
import androidx.compose.ui.semantics.SemanticsActions
import androidx.compose.ui.semantics.SemanticsConfiguration
import androidx.compose.ui.semantics.SemanticsNode
import androidx.compose.ui.semantics.SemanticsOwner
import androidx.compose.ui.semantics.SemanticsProperties
import androidx.compose.ui.semantics.getOrNull
import androidx.compose.ui.unit.IntSize
import org.rustmath.editor.headless.KeyboardTab
import org.rustmath.editor.model.InputValidation
import org.rustmath.model.LocaleDto
import org.rustmath.ui.i18n.uiStringsFor
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

@OptIn(InternalComposeUiApi::class)
class KeyboardSheetAccessibilityTest {
    private val strings = uiStringsFor(LocaleDto.EN)
    private var state by mutableStateOf(KeyboardSheetState())

    @Test
    fun separateSemanticClicksOpenThenReturnWithoutLocking() = withRow { key ->
        assertTrue(key(strings.tabAbc)[SemanticsActions.OnClick].action!!.invoke())
        assertEquals(KeyboardTab.ABC, state.activeTab)
        assertFalse(state.sheetLocked)
        assertTrue(key(strings.tabMain)[SemanticsActions.OnClick].action!!.invoke())
        assertEquals(KeyboardTab.MAIN, state.activeTab)
        assertFalse(state.sheetLocked)
    }

    @Test
    fun semanticLongClickLocksAndExposesLockState() = withRow { key ->
        val lock = assertNotNull(key(strings.tabFunctions).getOrNull(SemanticsActions.OnLongClick)?.action)
        assertTrue(lock())
        assertEquals(KeyboardTab.FUNCTIONS, state.activeTab)
        assertTrue(state.sheetLocked)
        val locked = key(strings.tabMain)
        assertFalse(locked.getOrNull(SemanticsProperties.StateDescription).isNullOrBlank())
        assertTrue(locked[SemanticsActions.OnClick].action!!.invoke())
        assertEquals(KeyboardTab.MAIN, state.activeTab)
        assertFalse(state.sheetLocked)
    }

    private fun withRow(check: ((String) -> SemanticsConfiguration) -> Unit) {
        lateinit var owner: SemanticsOwner
        val platform = object : PlatformContext by PlatformContext.Empty {
            override val semanticsOwnerListener = object : PlatformContext.SemanticsOwnerListener {
                override fun onSemanticsOwnerAppended(semanticsOwner: SemanticsOwner) { owner = semanticsOwner }
                override fun onSemanticsOwnerRemoved(semanticsOwner: SemanticsOwner) = Unit
                override fun onSemanticsChange(semanticsOwner: SemanticsOwner) = Unit
                override fun onLayoutChange(semanticsOwner: SemanticsOwner, semanticsNodeId: Int) = Unit
            }
        }
        val scene = CanvasLayersComposeScene(size = IntSize(600, 80), platformContext = platform)
        val canvas = Canvas(ImageBitmap(600, 80))
        var time = 0L
        try {
            scene.setContent {
                KeyboardControlRow(
                    sheetState = state,
                    validation = InputValidation.Empty,
                    enterShakeTick = 0,
                    strings = strings,
                    // Publish synchronously before the scene is drawn on the test thread.
                    onSheetKeyTap = { tab, ms ->
                        Snapshot.withMutableSnapshot { state = KeyboardGeometry.onSheetKeyTap(state, tab, ms) }
                    },
                    onSheetKeyLongPress = { tab ->
                        Snapshot.withMutableSnapshot { state = KeyboardGeometry.onSheetKeyLongPress(state, tab) }
                    },
                    onCommand = {},
                    onEnterAction = {},
                )
            }
            check { label ->
                scene.render(canvas, time)
                time += 1_000_000_000L
                assertNotNull(owner.rootSemanticsNode.findKey(label), "Missing accessible key: $label")
            }
        } finally {
            scene.close()
        }
    }

    private fun SemanticsNode.findKey(label: String): SemanticsConfiguration? =
        if (config.getOrNull(SemanticsProperties.ContentDescription)?.contains(label) == true) config
        else children.firstNotNullOfOrNull { it.findKey(label) }
}
