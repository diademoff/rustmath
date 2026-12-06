package org.rustmath.state

import kotlinx.coroutines.CancellationException
import kotlinx.coroutines.CoroutineScope
import kotlinx.coroutines.Job
import kotlinx.coroutines.delay
import kotlinx.coroutines.launch
import org.rustmath.model.ErrorCodeDto
import org.rustmath.model.ParseResponse
import org.rustmath.model.SolveErrorDto
import org.rustmath.model.SolveRequest
import org.rustmath.model.SolveResponse

/**
 * Single-flight live solve queue with preview-to-full upgrade and a small full-result LRU cache.
 * Results are delivered to [onResult] only when [isCurrent] still accepts the request.
 */
internal class LiveSolveCoordinator(
    private val scope: CoroutineScope,
    private val evaluate: suspend (SolveRequest) -> Pair<ParseResponse, SolveResponse?>,
    private val isCurrent: (SolveRequest) -> Boolean,
    private val onSolvingChanged: (Boolean) -> Unit,
    private val onResult: (SolveRequest, ParseResponse, SolveResponse?) -> Unit,
) {
    private val cache = LinkedHashMap<SolveRequestKey, SolveResponse>()
    private var debounceJob: Job? = null
    private var inFlightJob: Job? = null
    private var inFlightEval: SolveRequest? = null
    private var queuedEval: SolveRequest? = null

    /** Key of the response currently displayed by the UI. */
    var liveSolveKey: SolveRequestKey? = null
        internal set

    fun lookupFullCache(key: SolveRequestKey): SolveResponse? {
        val hit = cache.remove(key) ?: return null
        cache[key] = hit
        return hit
    }

    fun storeFullCache(key: SolveRequestKey, response: SolveResponse) {
        if (response.isPreview || !response.ok) return
        cache.remove(key)
        cache[key] = response
        if (cache.size > MAX_CACHE_ENTRIES) cache.remove(cache.keys.first())
    }

    fun clearCache() {
        cache.clear()
    }

    fun cancelDebounce() {
        debounceJob?.cancel()
        debounceJob = null
    }

    fun cancelQueued() {
        queuedEval = null
    }

    fun schedule(request: SolveRequest, debounceMs: Long) {
        cancelDebounce()
        cancelQueued()
        debounceJob = scope.launch {
            if (debounceMs > 0L) delay(debounceMs)
            enqueue(request)
        }
    }

    fun enqueue(request: SolveRequest) {
        if (inFlightJob?.isActive == true && request == inFlightEval) {
            if (queuedEval == request) queuedEval = null
            return
        }
        queuedEval = request
        if (inFlightJob?.isActive == true) return
        inFlightJob = scope.launch { drainQueue() }
    }

    private suspend fun drainQueue() {
        try {
            while (true) {
                val next = queuedEval ?: break
                queuedEval = null
                if (!isCurrent(next)) continue
                inFlightEval = next
                onSolvingChanged(true)
                val (parsed, solved) = runSafely(next)
                inFlightEval = null
                if (isCurrent(next)) onResult(next, parsed, solved)
            }
        } finally {
            inFlightEval = null
            onSolvingChanged(false)
        }
    }

    private suspend fun runSafely(request: SolveRequest): Pair<ParseResponse, SolveResponse?> = try {
        evaluate(request)
    } catch (ce: CancellationException) {
        throw ce
    } catch (err: Throwable) {
        val message = err.message ?: "Solver invocation failed"
        ParseResponse(ok = false, error = SolveErrorDto(ErrorCodeDto.INTERNAL_RENDER_ERROR, message)) to
            SolveResponse(ok = false, error = SolveErrorDto(ErrorCodeDto.INTERNAL_RENDER_ERROR, message))
    }

    private companion object {
        const val MAX_CACHE_ENTRIES = 8
    }
}
