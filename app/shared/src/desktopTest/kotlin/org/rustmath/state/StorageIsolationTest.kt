package org.rustmath.state

import java.io.File
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotEquals
import kotlin.test.assertNotNull

class StorageIsolationTest {
    @Test
    fun renderingTestsPersistOnlyInsideTheirPrivateDirectory() {
        val root = File(assertNotNull(System.getProperty("rustmath.storage.dir"))).canonicalFile
        val live = File(System.getProperty("user.home"), ".cache/rustmath_ui").canonicalFile
        assertNotEquals(live, root)
        LocalStorage.writeText("isolated_gallery", "fixture")
        assertEquals("fixture", File(root, "isolated_gallery.json").readText())
        assertEquals("fixture", LocalStorage.readText("isolated_gallery"))
    }
}
