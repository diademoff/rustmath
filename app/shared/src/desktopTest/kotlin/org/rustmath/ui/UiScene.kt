package org.rustmath.ui

import androidx.compose.runtime.Composable
import androidx.compose.runtime.snapshots.Snapshot
import androidx.compose.ui.InternalComposeUiApi
import androidx.compose.ui.graphics.Canvas
import androidx.compose.ui.graphics.ImageBitmap
import androidx.compose.ui.input.key.Key
import androidx.compose.ui.input.key.KeyEvent
import androidx.compose.ui.input.key.KeyEventType
import androidx.compose.ui.platform.PlatformContext
import androidx.compose.ui.scene.CanvasLayersComposeScene
import androidx.compose.ui.semantics.SemanticsActions
import androidx.compose.ui.semantics.SemanticsNode
import androidx.compose.ui.semantics.SemanticsOwner
import androidx.compose.ui.semantics.SemanticsProperties
import androidx.compose.ui.semantics.getOrNull
import androidx.compose.ui.unit.Density
import androidx.compose.ui.unit.IntSize
import kotlin.test.assertEquals
import kotlin.test.assertTrue
import org.rustmath.model.LocaleDto
import org.rustmath.ui.motion.ProvideFluidMotion
import org.rustmath.ui.theme.RustMathTheme
import org.rustmath.ui.theme.ThemeMode

@OptIn(InternalComposeUiApi::class)
internal class UiScene(
    theme: ThemeMode = ThemeMode.LIGHT,
    locale: LocaleDto = LocaleDto.EN,
    val density: Float = 1f,
    height: Int = 900,
    width: Int = 420,
    fontScale: Float = 1f,
    content: @Composable () -> Unit,
) : AutoCloseable {
    private lateinit var owner: SemanticsOwner
    private val platform = object : PlatformContext by PlatformContext.Empty {
        override val semanticsOwnerListener = object : PlatformContext.SemanticsOwnerListener {
            override fun onSemanticsOwnerAppended(semanticsOwner: SemanticsOwner) { owner = semanticsOwner }
            override fun onSemanticsOwnerRemoved(semanticsOwner: SemanticsOwner) = Unit
            override fun onSemanticsChange(semanticsOwner: SemanticsOwner) = Unit
            override fun onLayoutChange(semanticsOwner: SemanticsOwner, semanticsNodeId: Int) = Unit
        }
    }
    private val size = IntSize((width * density).toInt(), (height * density).toInt())
    private val canvas = Canvas(ImageBitmap(size.width, size.height))
    private val scene = CanvasLayersComposeScene(size = size, density = Density(density, fontScale), platformContext = platform)
    private var nanos = 0L

    init {
        scene.setContent {
            RustMathTheme(theme) {
                ProvideAppLocale(locale) { ProvideFluidMotion(userMotionScale = 0f, content = content) }
            }
        }
    }

    val nodes get() = descendants(owner.rootSemanticsNode)
    private fun descendants(node: SemanticsNode): List<SemanticsNode> = listOf(node) + node.children.flatMap(::descendants)

    fun press(key: Key) {
        scene.sendKeyEvent(KeyEvent(key = key, type = KeyEventType.KeyDown))
        scene.sendKeyEvent(KeyEvent(key = key, type = KeyEventType.KeyUp))
        render()
    }

    private fun frame() {
        Snapshot.sendApplyNotifications()
        nanos += 16_000_000L
        scene.render(canvas, nanos)
    }

    fun render() = repeat(3) { frame() }

    /** Let effects that request a second layout complete, without sleeping or polling wall time. */
    fun renderUntil(message: String, condition: () -> Boolean) {
        repeat(8) {
            frame()
            if (condition()) return
        }
        error(message)
    }

    override fun close() = scene.close()
}

internal fun UiScene.button(label: String): SemanticsNode {
    val matches = nodes.filter { node ->
        node.clickable && (node.hasText(label) || label in node.config.getOrNull(SemanticsProperties.ContentDescription).orEmpty())
    }
    assertEquals(1, matches.size, "Expected one clickable '$label'")
    return matches.single()
}

internal val SemanticsNode.clickable get() = SemanticsActions.OnClick in config
internal fun SemanticsNode.hasText(label: String) = config.getOrNull(SemanticsProperties.Text).orEmpty().any { it.text == label }
internal fun SemanticsNode.click() = assertTrue(config[SemanticsActions.OnClick].action!!.invoke())
