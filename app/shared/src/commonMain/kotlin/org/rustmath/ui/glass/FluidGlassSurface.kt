package org.rustmath.ui.glass

import androidx.compose.ui.Modifier
import androidx.compose.ui.draw.CacheDrawModifierNode
import androidx.compose.ui.draw.clip
import androidx.compose.ui.geometry.Offset
import androidx.compose.ui.geometry.Size
import androidx.compose.ui.geometry.toRect
import androidx.compose.ui.graphics.BlendMode
import androidx.compose.ui.graphics.Brush
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.graphics.ImageBitmap
import androidx.compose.ui.graphics.ImageShader
import androidx.compose.ui.graphics.Outline
import androidx.compose.ui.graphics.Paint
import androidx.compose.ui.graphics.Path
import androidx.compose.ui.graphics.Shader
import androidx.compose.ui.graphics.ShaderBrush
import androidx.compose.ui.graphics.Shape
import androidx.compose.ui.graphics.TileMode
import androidx.compose.ui.graphics.drawOutline
import androidx.compose.ui.graphics.drawscope.Stroke
import androidx.compose.ui.node.DelegatingNode
import androidx.compose.ui.node.ModifierNodeElement
import androidx.compose.ui.platform.InspectorInfo
import androidx.compose.ui.unit.Dp
import androidx.compose.ui.unit.LayoutDirection
import androidx.compose.ui.unit.dp
import org.rustmath.ui.theme.FluidEmphasis
import org.rustmath.ui.theme.FluidSpacing

private const val GRAIN_TILE_SIZE = 64

/**
 * Lazily created `64x64` anti-banding noise tile. Thread-safe via Kotlin `lazy` (SYNCHRONIZED).
 * Each glass surface creates its own [ShaderBrush] inside its draw cache to avoid cross-size cache
 * thrashing while sharing the single underlying native `ImageBitmap` + `ImageShader`.
 */
internal object SharedGrainTile {
    val bitmap: ImageBitmap by lazy {
        createGrainBitmap(
            size = GRAIN_TILE_SIZE,
            pixels = generateGrainArgbPixels(GRAIN_TILE_SIZE),
        )
    }

    val shader: Shader by lazy {
        ImageShader(bitmap, TileMode.Repeated, TileMode.Repeated)
    }
}

/**
 * Optical frosted chrome surface implemented as a [ModifierNodeElement] so parent recompositions
 * never invalidate the draw cache when parameters and bounds are unchanged:
 * - Translucent or opaque tonal tint (set [tint] to [Color.Transparent] if a parent `Surface` fills it)
 * - Repeating `64x64` anti-banding noise tile (`~3.5%` opacity) over dark glass
 * - Physical `2 px` hairline inner highlight (not density-scaled dp) drawn over children so edge
 *   accents never break the glass rim; disabled cleanly when [physicalHairlinePx] <= 0
 * - Set [clip] to `false` when an ancestor `Surface(shape = ...)` already clips to [shape]
 */
fun Modifier.opticalGlassChrome(
    shape: Shape,
    tint: Color,
    darkTheme: Boolean,
    hairlineAlpha: Float = if (darkTheme) 0.08f else 0.14f,
    grainAlpha: Float = 0.035f,
    physicalHairlinePx: Float = 2f,
    clip: Boolean = true,
): Modifier {
    val base = if (clip) this.clip(shape) else this
    return base then OpticalGlassChromeElement(
        shape = shape,
        tint = tint,
        darkTheme = darkTheme,
        hairlineAlpha = hairlineAlpha,
        grainAlpha = grainAlpha,
        physicalHairlinePx = physicalHairlinePx,
    )
}

/**
 * Smooth 9-stop smoothstep backdrop scrim implemented as a [ModifierNodeElement] so parent
 * recompositions never reallocate stop arrays or gradient shaders.
 */
fun Modifier.progressiveGlassScrim(
    baseColor: Color,
    maxAlpha: Float = 0.92f,
    fromBottom: Boolean = true,
): Modifier = this then ProgressiveGlassScrimElement(baseColor, maxAlpha, fromBottom)

/**
 * Fades scrollable edges only while content extends past that edge.
 * Implemented as a [ModifierNodeElement] caching gradient brushes per bounds/color/direction;
 * [canScrollStart] and [canScrollEnd] are read strictly inside the draw phase. Honors RTL.
 */
fun Modifier.conditionalEdgeFade(
    canScrollStart: () -> Boolean,
    canScrollEnd: () -> Boolean,
    fadeColor: Color = Color.Unspecified,
    fadeLength: Dp = FluidSpacing.Large,
    vertical: Boolean = false,
): Modifier = this then ConditionalEdgeFadeElement(canScrollStart, canScrollEnd, fadeColor, fadeLength, vertical)

private data class OpticalGlassChromeElement(
    val shape: Shape,
    val tint: Color,
    val darkTheme: Boolean,
    val hairlineAlpha: Float,
    val grainAlpha: Float,
    val physicalHairlinePx: Float,
) : ModifierNodeElement<OpticalGlassChromeNode>() {
    override fun create() = OpticalGlassChromeNode(shape, tint, darkTheme, hairlineAlpha, grainAlpha, physicalHairlinePx)

    override fun update(node: OpticalGlassChromeNode) {
        node.updateParams(shape, tint, darkTheme, hairlineAlpha, grainAlpha, physicalHairlinePx)
    }

    override fun InspectorInfo.inspectableProperties() {
        name = "opticalGlassChrome"
        properties["darkTheme"] = darkTheme
    }
}

private class OpticalGlassChromeNode(
    private var shape: Shape,
    private var tint: Color,
    private var darkTheme: Boolean,
    private var hairlineAlpha: Float,
    private var grainAlpha: Float,
    private var physicalHairlinePx: Float,
) : DelegatingNode() {
    // Lazily created only when dark glass draws grain so light-mode surfaces never touch grain bitmaps.
    private var grainBrush: ShaderBrush? = null

    private val drawNode = delegate(
        CacheDrawModifierNode {
            val outline = shape.createOutline(size, layoutDirection, this)
            val fillTint = tint.alpha > 0.001f
            val drawGrain = darkTheme && grainAlpha > 0f
            val activeGrainBrush = if (drawGrain) {
                grainBrush ?: ShaderBrush(SharedGrainTile.shader).also { grainBrush = it }
            } else {
                null
            }
            val drawHairline = physicalHairlinePx > 0f && hairlineAlpha > 0f
            val highlightColor = if (darkTheme) {
                Color.White.copy(alpha = hairlineAlpha)
            } else {
                Color.Black.copy(alpha = hairlineAlpha * 0.55f)
            }
            val hairlineStroke = if (drawHairline) Stroke(width = physicalHairlinePx * 2f) else null
            val path = if (drawHairline) {
                when (outline) {
                    is Outline.Generic -> outline.path
                    is Outline.Rounded -> Path().apply { addRoundRect(outline.roundRect) }
                    is Outline.Rectangle -> Path().apply { addRect(outline.rect) }
                }
            } else {
                null
            }
            onDrawWithContent {
                if (fillTint) drawOutline(outline = outline, color = tint)
                if (activeGrainBrush != null) drawOutline(outline = outline, brush = activeGrainBrush, alpha = grainAlpha)
                drawContent()
                if (path != null && hairlineStroke != null) {
                    drawPath(path = path, color = highlightColor, style = hairlineStroke)
                }
            }
        },
    )

    fun updateParams(
        shape: Shape,
        tint: Color,
        darkTheme: Boolean,
        hairlineAlpha: Float,
        grainAlpha: Float,
        physicalHairlinePx: Float,
    ) {
        if (this.shape == shape && this.tint == tint && this.darkTheme == darkTheme &&
            this.hairlineAlpha == hairlineAlpha && this.grainAlpha == grainAlpha &&
            this.physicalHairlinePx == physicalHairlinePx
        ) {
            return
        }
        this.shape = shape
        this.tint = tint
        this.darkTheme = darkTheme
        this.hairlineAlpha = hairlineAlpha
        this.grainAlpha = grainAlpha
        this.physicalHairlinePx = physicalHairlinePx
        drawNode.invalidateDrawCache()
    }
}

private data class ProgressiveGlassScrimElement(
    val baseColor: Color,
    val maxAlpha: Float,
    val fromBottom: Boolean,
) : ModifierNodeElement<ProgressiveGlassScrimNode>() {
    override fun create() = ProgressiveGlassScrimNode(baseColor, maxAlpha, fromBottom)

    override fun update(node: ProgressiveGlassScrimNode) {
        node.updateParams(baseColor, maxAlpha, fromBottom)
    }

    override fun InspectorInfo.inspectableProperties() {
        name = "progressiveGlassScrim"
        properties["fromBottom"] = fromBottom
    }
}

private class ProgressiveGlassScrimNode(
    private var baseColor: Color,
    private var maxAlpha: Float,
    private var fromBottom: Boolean,
) : DelegatingNode() {
    private val drawNode = delegate(
        CacheDrawModifierNode {
            val stops = smoothstepGradientStops(baseColor, maxAlpha, steps = 9, reverse = !fromBottom)
            val brush = Brush.verticalGradient(colorStops = stops)
            onDrawBehind { drawRect(brush = brush) }
        },
    )

    fun updateParams(baseColor: Color, maxAlpha: Float, fromBottom: Boolean) {
        if (this.baseColor == baseColor && this.maxAlpha == maxAlpha && this.fromBottom == fromBottom) return
        this.baseColor = baseColor
        this.maxAlpha = maxAlpha
        this.fromBottom = fromBottom
        drawNode.invalidateDrawCache()
    }
}

private data class ConditionalEdgeFadeElement(
    private val canScrollStart: () -> Boolean,
    private val canScrollEnd: () -> Boolean,
    private val fadeColor: Color,
    private val fadeLength: Dp,
    private val vertical: Boolean,
) : ModifierNodeElement<ConditionalEdgeFadeNode>() {
    override fun create() = ConditionalEdgeFadeNode(canScrollStart, canScrollEnd, fadeColor, fadeLength, vertical)

    override fun update(node: ConditionalEdgeFadeNode) {
        // Refreshes scroll-state lambdas without invalidating cached gradient brushes.
        node.updateParams(canScrollStart, canScrollEnd, fadeColor, fadeLength, vertical)
    }

    override fun InspectorInfo.inspectableProperties() {
        name = "conditionalEdgeFade"
        properties["vertical"] = vertical
    }
}

private class ConditionalEdgeFadeNode(
    private var canScrollStart: () -> Boolean,
    private var canScrollEnd: () -> Boolean,
    private var fadeColor: Color,
    private var fadeLength: Dp,
    private var vertical: Boolean,
) : DelegatingNode() {
    private val drawNode = delegate(
        CacheDrawModifierNode {
            val extentPx = fadeLength.toPx().coerceAtMost(if (vertical) size.height / 2f else size.width / 2f)
            val isRtl = !vertical && layoutDirection == LayoutDirection.Rtl
            // Over nested cards or glass, erase only this content's edges so the actual
            // surface underneath shows through. Allocate a layer only while overflowing.
            val mask = fadeColor == Color.Unspecified
            val pigment = if (mask) FluidEmphasis.EdgeMask else fadeColor
            val paint = if (mask) Paint() else null
            val bounds = size.toRect()
            val mode = if (mask) BlendMode.DstOut else BlendMode.SrcOver
            val leftOrTopStops = smoothstepGradientStops(pigment, maxAlpha = 1f, steps = 5, reverse = true)
            val rightOrBottomStops = smoothstepGradientStops(pigment, maxAlpha = 1f, steps = 5, reverse = false)
            val leftOrTopBrush = if (extentPx <= 1f) null else if (vertical) {
                Brush.verticalGradient(colorStops = leftOrTopStops, startY = 0f, endY = extentPx)
            } else {
                Brush.horizontalGradient(colorStops = leftOrTopStops, startX = 0f, endX = extentPx)
            }
            val rightOrBottomBrush = if (extentPx <= 1f) null else if (vertical) {
                Brush.verticalGradient(colorStops = rightOrBottomStops, startY = size.height - extentPx, endY = size.height)
            } else {
                Brush.horizontalGradient(colorStops = rightOrBottomStops, startX = size.width - extentPx, endX = size.width)
            }
            onDrawWithContent {
                val startVisible = canScrollStart()
                val endVisible = canScrollEnd()
                if ((!startVisible && !endVisible) || leftOrTopBrush == null || rightOrBottomBrush == null) {
                    drawContent()
                    return@onDrawWithContent
                }
                val canvas = drawContext.canvas
                if (paint != null) canvas.saveLayer(bounds, paint)
                try {
                    drawContent()
                    val area = if (vertical) Size(size.width, extentPx) else Size(extentPx, size.height)
                    val end = if (vertical) Offset(0f, size.height - extentPx) else Offset(size.width - extentPx, 0f)
                    val drawStart = if (isRtl) endVisible else startVisible
                    val drawEnd = if (isRtl) startVisible else endVisible
                    if (drawStart) drawRect(leftOrTopBrush, Offset.Zero, area, blendMode = mode)
                    if (drawEnd) drawRect(rightOrBottomBrush, end, area, blendMode = mode)
                } finally {
                    if (paint != null) canvas.restore()
                }
            }
        },
    )

    fun updateParams(
        canScrollStart: () -> Boolean,
        canScrollEnd: () -> Boolean,
        fadeColor: Color,
        fadeLength: Dp,
        vertical: Boolean,
    ) {
        this.canScrollStart = canScrollStart
        this.canScrollEnd = canScrollEnd
        if (this.fadeColor == fadeColor && this.fadeLength == fadeLength && this.vertical == vertical) return
        this.fadeColor = fadeColor
        this.fadeLength = fadeLength
        this.vertical = vertical
        drawNode.invalidateDrawCache()
    }
}
