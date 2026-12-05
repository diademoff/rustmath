package org.rustmath.state

import java.io.File

actual object LocalStorage {
    @Volatile
    private var baseDir: File? = null

    fun init(filesDir: File) {
        baseDir = File(filesDir, "rustmath_state").apply { mkdirs() }
    }

    actual fun readText(key: String): String? {
        val dir = baseDir ?: return null
        val file = File(dir, "$key.json")
        return runCatching { if (file.isFile) file.readText() else null }.getOrNull()
    }

    actual fun writeText(key: String, value: String) {
        val dir = baseDir ?: return
        runCatching {
            File(dir, "$key.json").writeText(value)
        }
    }
}
