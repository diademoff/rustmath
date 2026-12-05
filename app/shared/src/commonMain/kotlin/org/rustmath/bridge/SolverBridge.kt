package org.rustmath.bridge

import org.rustmath.model.ErrorCodeDto
import org.rustmath.model.ParseResponse
import org.rustmath.model.SolveErrorDto
import org.rustmath.model.SolveRequest
import org.rustmath.model.SolveResponse
import org.rustmath.model.SolverJson

expect object SolverBridge {
    fun solveJson(requestJson: String): String
    fun parseJson(protocolInput: String): String
    fun bridgeVersion(): String
}

interface SolverClient {
    fun parse(protocolInput: String): ParseResponse
    fun solve(request: SolveRequest): SolveResponse
    fun version(): String = "unknown"
}

object NativeSolverClient : SolverClient {
    override fun parse(protocolInput: String): ParseResponse {
        val raw = runCatching { SolverBridge.parseJson(protocolInput) }
            .getOrElse { err ->
                return ParseResponse(
                    ok = false,
                    error = SolveErrorDto(
                        code = ErrorCodeDto.PARSE_ERROR,
                        message = "Native bridge unavailable",
                        detail = err.message ?: err::class.simpleName.orEmpty(),
                    ),
                )
            }
        return runCatching { SolverJson.codec.decodeFromString<ParseResponse>(raw) }
            .getOrElse { err ->
                ParseResponse(
                    ok = false,
                    error = SolveErrorDto(
                        code = ErrorCodeDto.INTERNAL_RENDER_ERROR,
                        message = "Failed to decode parse response",
                        detail = err.message ?: raw.take(120),
                    ),
                )
            }
    }

    override fun solve(request: SolveRequest): SolveResponse {
        val encoded = SolverJson.codec.encodeToString(SolveRequest.serializer(), request)
        val raw = runCatching { SolverBridge.solveJson(encoded) }
            .getOrElse { err ->
                return SolveResponse(
                    ok = false,
                    problem = request.protocolInput,
                    error = SolveErrorDto(
                        code = ErrorCodeDto.INTERNAL_RENDER_ERROR,
                        message = "Native bridge unavailable",
                        detail = err.message ?: err::class.simpleName.orEmpty(),
                    ),
                )
            }
        return runCatching { SolverJson.codec.decodeFromString<SolveResponse>(raw) }
            .getOrElse { err ->
                SolveResponse(
                    ok = false,
                    problem = request.protocolInput,
                    error = SolveErrorDto(
                        code = ErrorCodeDto.INTERNAL_RENDER_ERROR,
                        message = "Failed to decode solve response",
                        detail = err.message ?: raw.take(120),
                    ),
                )
            }
    }

    override fun version(): String = runCatching { SolverBridge.bridgeVersion() }.getOrDefault("unavailable")
}
