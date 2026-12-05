package org.rustmath.state

expect object LocalStorage {
    fun readText(key: String): String?
    fun writeText(key: String, value: String)
}
