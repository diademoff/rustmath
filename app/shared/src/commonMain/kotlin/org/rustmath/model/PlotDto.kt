package org.rustmath.model

import kotlinx.serialization.SerialName
import kotlinx.serialization.Serializable

const val PLOT_MICRO_SCALE: Float = 1_000_000f

@Serializable
enum class PlotKindDto {
    @SerialName("function")
    FUNCTION,

    @SerialName("conic")
    CONIC,

    @SerialName("definite_area")
    DEFINITE_AREA,

    @SerialName("argand")
    ARGAND,
}

@Serializable
enum class PlotStrokeDto {
    @SerialName("primary")
    PRIMARY,

    @SerialName("secondary")
    SECONDARY,

    @SerialName("asymptote")
    ASYMPTOTE,

    @SerialName("directrix")
    DIRECTRIX,

    @SerialName("guide")
    GUIDE,
}

@Serializable
enum class PlotMarkerKindDto {
    @SerialName("intercept")
    INTERCEPT,

    @SerialName("local_min")
    LOCAL_MIN,

    @SerialName("local_max")
    LOCAL_MAX,

    @SerialName("inflection")
    INFLECTION,

    @SerialName("center")
    CENTER,

    @SerialName("focus")
    FOCUS,

    @SerialName("vertex")
    VERTEX,

    @SerialName("split_zero")
    SPLIT_ZERO,

    @SerialName("complex_root")
    COMPLEX_ROOT,
}

@Serializable
data class PlotPointDto(
    @SerialName("x_micros")
    val xMicros: Long = 0L,
    @SerialName("y_micros")
    val yMicros: Long = 0L,
) {
    val x: Float get() = xMicros / PLOT_MICRO_SCALE
    val y: Float get() = yMicros / PLOT_MICRO_SCALE
}

@Serializable
data class PlotSegmentDto(
    val points: List<PlotPointDto> = emptyList(),
    val closed: Boolean = false,
    val style: PlotStrokeDto = PlotStrokeDto.PRIMARY,
)

@Serializable
data class PlotShadedRegionDto(
    val polygon: List<PlotPointDto> = emptyList(),
    val positive: Boolean = true,
)

@Serializable
data class PlotMarkerDto(
    @SerialName("x_micros")
    val xMicros: Long = 0L,
    @SerialName("y_micros")
    val yMicros: Long = 0L,
    val label: String = "",
    val kind: PlotMarkerKindDto = PlotMarkerKindDto.INTERCEPT,
) {
    val x: Float get() = xMicros / PLOT_MICRO_SCALE
    val y: Float get() = yMicros / PLOT_MICRO_SCALE
}

@Serializable
data class PlotVectorDto(
    @SerialName("x_micros")
    val xMicros: Long = 0L,
    @SerialName("y_micros")
    val yMicros: Long = 0L,
    val label: String = "",
    val primary: Boolean = false,
    @SerialName("angle_mdeg")
    val angleMdeg: Long? = null,
) {
    val x: Float get() = xMicros / PLOT_MICRO_SCALE
    val y: Float get() = yMicros / PLOT_MICRO_SCALE
    val angleDegrees: Float? get() = angleMdeg?.let { it / 1000f }
}

@Serializable
data class PlotCircleDto(
    @SerialName("cx_micros")
    val cxMicros: Long = 0L,
    @SerialName("cy_micros")
    val cyMicros: Long = 0L,
    @SerialName("radius_micros")
    val radiusMicros: Long = 0L,
    val style: PlotStrokeDto = PlotStrokeDto.PRIMARY,
) {
    val cx: Float get() = cxMicros / PLOT_MICRO_SCALE
    val cy: Float get() = cyMicros / PLOT_MICRO_SCALE
    val radius: Float get() = radiusMicros / PLOT_MICRO_SCALE
}

@Serializable
data class PlotDataDto(
    val kind: PlotKindDto = PlotKindDto.FUNCTION,
    val title: String = "",
    @SerialName("x_label")
    val xLabel: String = "x",
    @SerialName("y_label")
    val yLabel: String = "y",
    @SerialName("x_min_micros")
    val xMinMicros: Long = -6_000_000L,
    @SerialName("x_max_micros")
    val xMaxMicros: Long = 6_000_000L,
    @SerialName("y_min_micros")
    val yMinMicros: Long = -6_000_000L,
    @SerialName("y_max_micros")
    val yMaxMicros: Long = 6_000_000L,
    @SerialName("equal_aspect")
    val equalAspect: Boolean = false,
    val segments: List<PlotSegmentDto> = emptyList(),
    val shaded: List<PlotShadedRegionDto> = emptyList(),
    val markers: List<PlotMarkerDto> = emptyList(),
    val vectors: List<PlotVectorDto> = emptyList(),
    val circles: List<PlotCircleDto> = emptyList(),
) {
    val xMin: Float get() = xMinMicros / PLOT_MICRO_SCALE
    val xMax: Float get() = xMaxMicros / PLOT_MICRO_SCALE
    val yMin: Float get() = yMinMicros / PLOT_MICRO_SCALE
    val yMax: Float get() = yMaxMicros / PLOT_MICRO_SCALE
}
