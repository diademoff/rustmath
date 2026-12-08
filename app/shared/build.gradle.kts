import org.jetbrains.kotlin.gradle.dsl.JvmTarget

plugins {
    alias(libs.plugins.kotlinMultiplatform)
    alias(libs.plugins.androidLibrary)
    alias(libs.plugins.composeMultiplatform)
    alias(libs.plugins.composeCompiler)
    alias(libs.plugins.kotlinSerialization)
}

kotlin {
    sourceSets.all {
        languageSettings.optIn("kotlinx.serialization.ExperimentalSerializationApi")
    }

    androidTarget {
        compilerOptions {
            jvmTarget.set(JvmTarget.JVM_17)
        }
    }

    jvm("desktop") {
        compilerOptions {
            jvmTarget.set(JvmTarget.JVM_17)
        }
    }

    sourceSets {
        commonMain.dependencies {
            implementation(compose.runtime)
            implementation(compose.foundation)
            implementation(compose.material3)
            implementation(compose.ui)
            implementation(libs.kotlinx.serialization.json)
            implementation(libs.kotlinx.coroutines.core)
        }

        commonTest.dependencies {
            implementation(kotlin("test"))
            implementation(libs.kotlinx.coroutines.test)
        }

        androidMain.dependencies {
            implementation(libs.androidx.core.ktx)
            implementation(libs.androidx.activity.compose)
        }

        val desktopMain by getting {
            resources.srcDir("src/commonMain/resources")
            dependencies {
                implementation(compose.desktop.currentOs)
                implementation(libs.kotlinx.coroutines.swing)
            }
        }

        val desktopTest by getting {
            dependencies {
                implementation(kotlin("test"))
            }
        }
    }
}

android {
    namespace = "org.rustmath.shared"
    compileSdk = 36

    defaultConfig {
        minSdk = 24
    }

    sourceSets["main"].assets.srcDir("src/commonMain/resources")

    compileOptions {
        sourceCompatibility = JavaVersion.VERSION_17
        targetCompatibility = JavaVersion.VERSION_17
    }
}

val kotlinModules = listOf("commonMain", "commonTest", "androidMain", "desktopMain", "desktopTest")

tasks.register("checkKotlinModularity") {
    group = "verification"
    description = "Fails when a Kotlin source file exceeds the 500-line hard cap."
    val sourceRoot = layout.projectDirectory.dir("src")
    doLast {
        val soft: MutableList<String> = mutableListOf()
        val hard: MutableList<String> = mutableListOf()
        kotlinModules.forEach { module ->
            sourceRoot.dir("$module/kotlin").asFile.walkTopDown()
                .filter { it.isFile && it.extension == "kt" }
                .forEach { file ->
                    val lines = file.readLines().size
                    val path = file.relativeTo(sourceRoot.asFile).invariantSeparatorsPath
                    when {
                        lines > 500 -> hard += "$path ($lines lines)"
                        lines > 350 -> soft += "$path ($lines lines)"
                    }
                }
        }
        soft.forEach { logger.lifecycle("checkKotlinModularity: note: $it exceeds 350 lines") }
        if (hard.isNotEmpty()) {
            throw GradleException("Kotlin files exceed 500 lines:\n" + hard.joinToString("\n") { " - $it" })
        }
    }
}

tasks.named("check") {
    dependsOn("checkKotlinModularity")
}

tasks.withType<Test>().configureEach {
    val nativeDir = rootProject.file("desktopApp/native")
    systemProperty("rustmath.native.dir", nativeDir.absolutePath)
    val corpusFile = rootProject.file("../crates/math-core/tests/fixtures/inputs_144.json")
    systemProperty("rustmath.corpus.path", corpusFile.absolutePath)
    val contractFile = rootProject.file("../crates/math-core/tests/fixtures/protocol_contract.json")
    systemProperty("rustmath.contract.path", contractFile.absolutePath)
}
