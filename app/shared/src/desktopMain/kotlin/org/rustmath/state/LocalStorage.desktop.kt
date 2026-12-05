package org.rustmath.state

import java.io.File

actual object LocalStorage {
    private val dir: File by lazy {
        val home = System.getProperty("user.home") ?: "."
        File(home, ".cache/rustmath_ui").apply { mkdirs() }
    }

    actual fun readText(key: String): String? {
        val file = File(dir, "$key.json")
        return runCatching { if (file.isFile) file.readText() else null }.getOrNull()
    }

    actual fun writeText(key: String, value: String) {
        runCatching { File(dir, "$key.json").writeText(value) }
    }
}
