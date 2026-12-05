package org.rustmath.bridge

internal object NativeBridge {
    init {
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
