package org.rustmath.ui.screens.steps

import androidx.compose.ui.InternalComposeUiApi
import androidx.compose.ui.geometry.Rect
import androidx.compose.ui.graphics.Canvas
import androidx.compose.ui.graphics.ImageBitmap
import androidx.compose.ui.input.pointer.PointerEventType
import androidx.compose.ui.input.pointer.PointerType
import androidx.compose.ui.platform.PlatformContext
import androidx.compose.ui.scene.CanvasLayersComposeScene
import androidx.compose.ui.semantics.SemanticsActions
import androidx.compose.ui.semantics.SemanticsNode
import androidx.compose.ui.semantics.SemanticsOwner
import androidx.compose.ui.semantics.SemanticsProperties
import androidx.compose.ui.semantics.getOrNull
import androidx.compose.ui.unit.Density
import androidx.compose.ui.unit.IntSize
import androidx.compose.ui.unit.LayoutDirection
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue
import org.rustmath.model.LocaleDto
import org.rustmath.ui.ProvideAppLocale
import org.rustmath.ui.i18n.uiStringsFor
import org.rustmath.ui.motion.ProvideFluidMotion
import org.rustmath.ui.theme.RustMathTheme
import org.rustmath.ui.theme.ThemeMode

@OptIn(InternalComposeUiApi::class)
class StepGuideAccessibilityTest {
    @Test
    fun narrowGuideKeepsBothLargeTextActionsReachable() {
        checkGuide(LocaleDto.RU, rtl = false)
        checkGuide(LocaleDto.AR, rtl = true)
    }

    private fun checkGuide(locale: LocaleDto, rtl: Boolean) {
        lateinit var owner: SemanticsOwner
        val platform = object : PlatformContext by PlatformContext.Empty {
            override val semanticsOwnerListener = object : PlatformContext.SemanticsOwnerListener {
                override fun onSemanticsOwnerAppended(semanticsOwner: SemanticsOwner) { owner = semanticsOwner }
                override fun onSemanticsOwnerRemoved(semanticsOwner: SemanticsOwner) = Unit
                override fun onSemanticsChange(semanticsOwner: SemanticsOwner) = Unit
                override fun onLayoutChange(semanticsOwner: SemanticsOwner, semanticsNodeId: Int) = Unit
            }
        }
        val size = IntSize(280, 480)
        val canvas = Canvas(ImageBitmap(size.width, size.height))
        val scene = CanvasLayersComposeScene(size = size, density = Density(1f, 2f), platformContext = platform)
        val strings = uiStringsFor(locale)
        val clicks = mutableListOf<String>()
        var clearance = 0f
        try {
            scene.setContent {
                RustMathTheme(ThemeMode.LIGHT) {
                    ProvideAppLocale(locale) {
                        ProvideFluidMotion(userMotionScale = 0f) {
                            StepGuideControls(
                                GuideControlsMode.WALKING, strings,
                                onPrevious = { clicks.add("previous") },
                                onNext = { clicks.add("next") },
                                onClearanceChange = { clearance = it.value },
                            )
                        }
                    }
                }
            }
            scene.render(canvas, 0L)
            val buttons = descendants(owner.rootSemanticsNode).filter { SemanticsActions.OnClick in it.config }
            val previous = buttons.single {
                strings.previousStep in it.config.getOrNull(SemanticsProperties.ContentDescription).orEmpty()
            }.boundsInRoot
            val next = buttons.single {
                it.config.getOrNull(SemanticsProperties.Text).orEmpty().any { text -> text.text == strings.nextStepGuide }
            }.boundsInRoot
            checkBounds(previous, next, rtl)
            assertTrue(clearance > maxOf(previous.bottom, next.bottom), "Last step must clear the whole guide bar")
            listOf(previous, next).forEachIndexed { index, bounds ->
                val time = 100L + index * 100L
                scene.sendPointerEvent(PointerEventType.Press, bounds.center, type = PointerType.Touch, timeMillis = time)
                scene.sendPointerEvent(PointerEventType.Release, bounds.center, type = PointerType.Touch, timeMillis = time + 20)
                scene.render(canvas, (time + 30) * 1_000_000L)
            }
            assertEquals(listOf("previous", "next"), clicks)
        } finally {
            scene.close()
        }
    }

    private fun descendants(node: SemanticsNode): List<SemanticsNode> = listOf(node) + node.children.flatMap(::descendants)

    private fun checkBounds(previous: Rect, next: Rect, rtl: Boolean) {
        for (bounds in listOf(previous, next)) {
            assertTrue(bounds.width >= 48f && bounds.height >= 48f, "Undersized target: $bounds")
            assertTrue(bounds.left >= 20f && bounds.right <= 260f, "Outside horizontal padding: $bounds")
        }
        assertTrue(if (rtl) next.right <= previous.left else previous.right <= next.left, "$previous / $next")
    }

    @Test
    fun navigationMirrorsPushAndPopAndDisablesTravelForReducedMotion() {
        assertEquals(1, LayoutDirection.Ltr.navigationSign(1f))
        assertEquals(-1, LayoutDirection.Rtl.navigationSign(1f))
        assertEquals(-1, LayoutDirection.Ltr.navigationSign(1f, forward = false))
        assertEquals(1, LayoutDirection.Rtl.navigationSign(1f, forward = false))
        for (direction in LayoutDirection.entries) {
            assertEquals(0, direction.navigationSign(0f))
            assertEquals(0, direction.navigationSign(0f, forward = false))
        }
    }
}
