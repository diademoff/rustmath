package org.rustmath.bridge

import java.io.File

internal object NativeBridge {
    init {
        loadNativeLibrary()
    }

    private fun loadNativeLibrary() {
        val configuredDir = System.getProperty("rustmath.native.dir")
            ?: System.getenv("RUSTMATH_DESKTOP_NATIVE_DIR")
        val libName = System.mapLibraryName("rustmath_bridge")
        if (!configuredDir.isNullOrBlank()) {
            val candidate = File(configuredDir, libName)
            if (candidate.isFile) {
                System.load(candidate.absolutePath)
                return
            }
        }
        val fallbackPaths = listOf(
            File("desktopApp/native", libName),
            File("../desktopApp/native", libName),
            File("app/desktopApp/native", libName),
        )
        for (file in fallbackPaths) {
            if (file.isFile) {
                System.load(file.absolutePath)
                return
            }
        }
        System.loadLibrary("rustmath_bridge")
    }

    @JvmStatic
    external fun solveJson(requestJson: String): String

    @JvmStatic
    external fun parseJson(protocolInput: String): String

    @JvmStatic
    external fun bridgeVersion(): String
}

actual object SolverBridge {
    actual fun solveJson(requestJson: String): String = NativeBridge.solveJson(requestJson)
    actual fun parseJson(protocolInput: String): String = NativeBridge.parseJson(protocolInput)
    actual fun bridgeVersion(): String = NativeBridge.bridgeVersion()
}
