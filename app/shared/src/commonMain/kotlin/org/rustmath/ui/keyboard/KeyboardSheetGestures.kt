package org.rustmath.ui.keyboard

import androidx.compose.foundation.border
import androidx.compose.foundation.focusable
import androidx.compose.foundation.gestures.awaitEachGesture
import androidx.compose.foundation.gestures.awaitFirstDown
import androidx.compose.foundation.gestures.waitForUpOrCancellation
import androidx.compose.material3.MaterialTheme
import androidx.compose.runtime.Composable
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.remember
import androidx.compose.runtime.setValue
import androidx.compose.ui.Modifier
import androidx.compose.ui.focus.onFocusChanged
import androidx.compose.ui.input.key.Key
import androidx.compose.ui.input.key.KeyEventType
import androidx.compose.ui.input.key.key
import androidx.compose.ui.input.key.onKeyEvent
import androidx.compose.ui.input.key.type
import androidx.compose.ui.input.pointer.PointerEventTimeoutCancellationException
import androidx.compose.ui.input.pointer.pointerInput
import androidx.compose.ui.semantics.Role
import androidx.compose.ui.semantics.onClick
import androidx.compose.ui.semantics.role
import androidx.compose.ui.semantics.semantics
import androidx.compose.ui.unit.dp
import org.rustmath.editor.headless.KeyboardTab
import org.rustmath.ui.theme.FluidShapes

// Pointer gestures already own taps and holds. Activate once on a matching key release.
@Composable
internal fun Modifier.keyboardButton(activate: () -> Unit): Modifier {
    var focused by remember { mutableStateOf(false) }
    var down by remember { mutableStateOf<Key?>(null) }
    return this
        .then(if (focused) Modifier.border(2.dp, MaterialTheme.colorScheme.primary, FluidShapes.CardCompact) else Modifier)
        .semantics {
            role = Role.Button
            onClick { activate(); true }
        }
        .onFocusChanged {
            focused = it.isFocused
            if (!focused) down = null
        }
        .onKeyEvent { event ->
            val key = event.key
            if (key != Key.Enter && key != Key.NumPadEnter && key != Key.Spacebar) return@onKeyEvent false
            if (event.type == KeyEventType.KeyDown) down = key
            if (event.type == KeyEventType.KeyUp && down == key) {
                down = null
                activate()
            }
            true
        }
        .focusable()
}

internal fun Modifier.sheetGestures(
    sheet: KeyboardTab,
    onTap: (Long) -> Unit,
    onLongPress: () -> Unit,
): Modifier = pointerInput(sheet) {
    val longPressMs = viewConfiguration.longPressTimeoutMillis
    awaitEachGesture {
        awaitFirstDown(requireUnconsumed = false).consume()
        val up = try {
            withTimeout(longPressMs) { waitForUpOrCancellation() }
        } catch (_: PointerEventTimeoutCancellationException) {
            onLongPress()
            waitForUpOrCancellation()?.consume()
            return@awaitEachGesture
        }
        if (up != null) {
            up.consume()
            onTap(up.uptimeMillis)
        }
    }
}
