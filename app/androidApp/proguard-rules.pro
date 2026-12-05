# Preserve JNI native bridge entry points
-keep class org.rustmath.bridge.NativeBridge {
    *;
}

# Preserve kotlinx.serialization DTOs and editor models
-keepclassmembers class org.rustmath.model.** {
    *** Companion;
    *** serializer(...);
}
-keepclassmembers class org.rustmath.editor.model.** {
    *** Companion;
    *** serializer(...);
}
