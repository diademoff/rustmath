package org.rustmath.ui.icons

import androidx.compose.ui.graphics.Color
import androidx.compose.ui.graphics.PathFillType
import androidx.compose.ui.graphics.SolidColor
import androidx.compose.ui.graphics.StrokeCap
import androidx.compose.ui.graphics.StrokeJoin
import androidx.compose.ui.graphics.vector.ImageVector
import androidx.compose.ui.graphics.vector.path
import androidx.compose.ui.unit.dp

/**
 * Compact hand-authored Material-style vector icons to avoid pulling `material-icons-extended`
 * (keeping Android release packages small and build times fast).
 */
object RustMathIcons {
    private fun strokeIcon(name: String, block: ImageVector.Builder.() -> Unit): ImageVector =
        ImageVector.Builder(
            name = name,
            defaultWidth = 24.dp,
            defaultHeight = 24.dp,
            viewportWidth = 24f,
            viewportHeight = 24f,
        ).apply(block).build()

    val ArrowBack: ImageVector by lazy {
        strokeIcon("ArrowBack") {
            path(
                stroke = SolidColor(Color.Black),
                strokeLineWidth = 2f,
                strokeLineCap = StrokeCap.Round,
                strokeLineJoin = StrokeJoin.Round,
            ) {
                moveTo(19f, 12f)
                lineTo(5f, 12f)
                moveTo(12f, 19f)
                lineTo(5f, 12f)
                lineTo(12f, 5f)
            }
        }
    }

    val ArrowForward: ImageVector by lazy {
        strokeIcon("ArrowForward") {
            path(
                stroke = SolidColor(Color.Black),
                strokeLineWidth = 2f,
                strokeLineCap = StrokeCap.Round,
                strokeLineJoin = StrokeJoin.Round,
            ) {
                moveTo(5f, 12f)
                lineTo(19f, 12f)
                moveTo(12f, 5f)
                lineTo(19f, 12f)
                lineTo(12f, 19f)
            }
        }
    }

    val Close: ImageVector by lazy {
        strokeIcon("Close") {
            path(
                stroke = SolidColor(Color.Black),
                strokeLineWidth = 2f,
                strokeLineCap = StrokeCap.Round,
            ) {
                moveTo(6f, 6f)
                lineTo(18f, 18f)
                moveTo(18f, 6f)
                lineTo(6f, 18f)
            }
        }
    }

    val History: ImageVector by lazy {
        strokeIcon("History") {
            path(
                stroke = SolidColor(Color.Black),
                strokeLineWidth = 2f,
                strokeLineCap = StrokeCap.Round,
                strokeLineJoin = StrokeJoin.Round,
            ) {
                moveTo(3f, 12f)
                arcTo(9f, 9f, 0f, true, true, 6.2f, 18.9f)
                moveTo(3f, 6f)
                lineTo(3f, 12f)
                lineTo(9f, 12f)
                moveTo(12f, 7f)
                lineTo(12f, 12f)
                lineTo(15.5f, 14f)
            }
        }
    }

    val Settings: ImageVector by lazy {
        strokeIcon("Settings") {
            path(
                stroke = SolidColor(Color.Black),
                strokeLineWidth = 2f,
                strokeLineCap = StrokeCap.Round,
                strokeLineJoin = StrokeJoin.Round,
            ) {
                moveTo(12f, 15f)
                arcTo(3f, 3f, 0f, true, false, 12f, 9f)
                arcTo(3f, 3f, 0f, true, false, 12f, 15f)
                moveTo(12f, 3f)
                lineTo(12f, 5f)
                moveTo(12f, 19f)
                lineTo(12f, 21f)
                moveTo(4.2f, 7.5f)
                lineTo(6f, 8.5f)
                moveTo(18f, 15.5f)
                lineTo(19.8f, 16.5f)
                moveTo(4.2f, 16.5f)
                lineTo(6f, 15.5f)
                moveTo(18f, 8.5f)
                lineTo(19.8f, 7.5f)
            }
        }
    }

    val KeyboardToggle: ImageVector by lazy {
        strokeIcon("KeyboardToggle") {
            path(
                stroke = SolidColor(Color.Black),
                strokeLineWidth = 1.8f,
                strokeLineCap = StrokeCap.Round,
                strokeLineJoin = StrokeJoin.Round,
            ) {
                moveTo(3f, 6f)
                lineTo(21f, 6f)
                lineTo(21f, 17f)
                lineTo(3f, 17f)
                close()
                moveTo(7f, 10f)
                lineTo(8.5f, 10f)
                moveTo(11.2f, 10f)
                lineTo(12.8f, 10f)
                moveTo(15.5f, 10f)
                lineTo(17f, 10f)
                moveTo(8f, 13.5f)
                lineTo(16f, 13.5f)
            }
        }
    }

    val Examples: ImageVector by lazy {
        strokeIcon("Examples") {
            path(
                stroke = SolidColor(Color.Black),
                strokeLineWidth = 2f,
                strokeLineCap = StrokeCap.Round,
                strokeLineJoin = StrokeJoin.Round,
            ) {
                moveTo(4f, 6f)
                lineTo(20f, 6f)
                moveTo(4f, 12f)
                lineTo(16f, 12f)
                moveTo(4f, 18f)
                lineTo(12f, 18f)
            }
        }
    }

    val Verified: ImageVector by lazy {
        strokeIcon("Verified") {
            path(
                stroke = SolidColor(Color.Black),
                strokeLineWidth = 2f,
                strokeLineCap = StrokeCap.Round,
                strokeLineJoin = StrokeJoin.Round,
            ) {
                moveTo(12f, 3f)
                lineTo(19f, 6f)
                lineTo(19f, 12f)
                curveTo(19f, 16.5f, 15.9f, 19.8f, 12f, 21f)
                curveTo(8.1f, 19.8f, 5f, 16.5f, 5f, 12f)
                lineTo(5f, 6f)
                close()
                moveTo(9f, 12.2f)
                lineTo(11.2f, 14.4f)
                lineTo(15.3f, 10f)
            }
        }
    }

    val Copy: ImageVector by lazy {
        strokeIcon("Copy") {
            path(
                stroke = SolidColor(Color.Black),
                strokeLineWidth = 1.8f,
                strokeLineCap = StrokeCap.Round,
                strokeLineJoin = StrokeJoin.Round,
            ) {
                moveTo(9f, 9f)
                lineTo(19f, 9f)
                lineTo(19f, 20f)
                lineTo(9f, 20f)
                close()
                moveTo(15f, 9f)
                lineTo(15f, 5f)
                lineTo(5f, 5f)
                lineTo(5f, 16f)
                lineTo(9f, 16f)
            }
        }
    }

    val Undo: ImageVector by lazy {
        strokeIcon("Undo") {
            path(
                stroke = SolidColor(Color.Black),
                strokeLineWidth = 2f,
                strokeLineCap = StrokeCap.Round,
                strokeLineJoin = StrokeJoin.Round,
            ) {
                moveTo(9f, 7f)
                lineTo(4f, 11f)
                lineTo(9f, 15f)
                moveTo(4f, 11f)
                lineTo(15f, 11f)
                curveTo(18f, 11f, 20f, 13f, 20f, 16f)
                curveTo(20f, 17.8f, 19f, 19f, 17.5f, 19.5f)
            }
        }
    }

    val Redo: ImageVector by lazy {
        strokeIcon("Redo") {
            path(
                stroke = SolidColor(Color.Black),
                strokeLineWidth = 2f,
                strokeLineCap = StrokeCap.Round,
                strokeLineJoin = StrokeJoin.Round,
            ) {
                moveTo(15f, 7f)
                lineTo(20f, 11f)
                lineTo(15f, 15f)
                moveTo(20f, 11f)
                lineTo(9f, 11f)
                curveTo(6f, 11f, 4f, 13f, 4f, 16f)
                curveTo(4f, 17.8f, 5f, 19f, 6.5f, 19.5f)
            }
        }
    }

    val Lightbulb: ImageVector by lazy {
        strokeIcon("Lightbulb") {
            path(
                stroke = SolidColor(Color.Black),
                strokeLineWidth = 1.8f,
                strokeLineCap = StrokeCap.Round,
                strokeLineJoin = StrokeJoin.Round,
            ) {
                moveTo(9f, 18f)
                lineTo(15f, 18f)
                moveTo(10f, 21f)
                lineTo(14f, 21f)
                moveTo(12f, 3f)
                curveTo(8.5f, 3f, 6f, 5.6f, 6f, 9f)
                curveTo(6f, 11.4f, 7.4f, 13.1f, 8.8f, 14.5f)
                curveTo(9.2f, 14.9f, 9.5f, 15.5f, 9.5f, 16f)
                lineTo(14.5f, 16f)
                curveTo(14.5f, 15.5f, 14.8f, 14.9f, 15.2f, 14.5f)
                curveTo(16.6f, 13.1f, 18f, 11.4f, 18f, 9f)
                curveTo(18f, 5.6f, 15.5f, 3f, 12f, 3f)
                close()
            }
        }
    }

    val SwapHoriz: ImageVector by lazy {
        strokeIcon("SwapHoriz") {
            path(
                stroke = SolidColor(Color.Black),
                strokeLineWidth = 2f,
                strokeLineCap = StrokeCap.Round,
                strokeLineJoin = StrokeJoin.Round,
            ) {
                moveTo(4f, 9f)
                lineTo(20f, 9f)
                moveTo(16f, 5f)
                lineTo(20f, 9f)
                lineTo(16f, 13f)
                moveTo(20f, 16f)
                lineTo(4f, 16f)
                moveTo(8f, 12f)
                lineTo(4f, 16f)
                lineTo(8f, 20f)
            }
        }
    }

    val ChevronDown: ImageVector by lazy {
        strokeIcon("ChevronDown") {
            path(
                stroke = SolidColor(Color.Black),
                strokeLineWidth = 2f,
                strokeLineCap = StrokeCap.Round,
                strokeLineJoin = StrokeJoin.Round,
            ) {
                moveTo(6f, 9f)
                lineTo(12f, 15f)
                lineTo(18f, 9f)
            }
        }
    }

    val ChevronLeft: ImageVector by lazy {
        strokeIcon("ChevronLeft") {
            path(
                stroke = SolidColor(Color.Black),
                strokeLineWidth = 2f,
                strokeLineCap = StrokeCap.Round,
                strokeLineJoin = StrokeJoin.Round,
            ) {
                moveTo(15f, 6f)
                lineTo(9f, 12f)
                lineTo(15f, 18f)
            }
        }
    }

    val ChevronRight: ImageVector by lazy {
        strokeIcon("ChevronRight") {
            path(
                stroke = SolidColor(Color.Black),
                strokeLineWidth = 2f,
                strokeLineCap = StrokeCap.Round,
                strokeLineJoin = StrokeJoin.Round,
            ) {
                moveTo(9f, 6f)
                lineTo(15f, 12f)
                lineTo(9f, 18f)
            }
        }
    }

    val QuestionMark: ImageVector by lazy {
        strokeIcon("QuestionMark") {
            path(
                stroke = SolidColor(Color.Black),
                strokeLineWidth = 2f,
                strokeLineCap = StrokeCap.Round,
                strokeLineJoin = StrokeJoin.Round,
            ) {
                moveTo(9.1f, 9f)
                curveTo(9.4f, 7.2f, 10.6f, 6f, 12.2f, 6f)
                curveTo(13.9f, 6f, 15.1f, 7.1f, 15.1f, 8.7f)
                curveTo(15.1f, 10.3f, 13.7f, 11.1f, 12.5f, 11.9f)
                curveTo(12.1f, 12.2f, 12f, 12.7f, 12f, 13.5f)
                moveTo(12f, 17.5f)
                lineTo(12f, 17.6f)
            }
        }
    }

    val Check: ImageVector by lazy {
        strokeIcon("Check") {
            path(
                stroke = SolidColor(Color.Black),
                strokeLineWidth = 2.2f,
                strokeLineCap = StrokeCap.Round,
                strokeLineJoin = StrokeJoin.Round,
            ) {
                moveTo(5f, 12.5f)
                lineTo(9.5f, 17f)
                lineTo(19f, 7.5f)
            }
        }
    }

    val Graph: ImageVector by lazy {
        strokeIcon("Graph") {
            path(
                stroke = SolidColor(Color.Black),
                strokeLineWidth = 1.9f,
                strokeLineCap = StrokeCap.Round,
                strokeLineJoin = StrokeJoin.Round,
            ) {
                moveTo(4f, 19f)
                lineTo(20f, 19f)
                moveTo(5f, 5f)
                lineTo(5f, 19f)
                moveTo(7f, 15.5f)
                curveTo(9.5f, 8.5f, 13.5f, 14.5f, 18.5f, 7f)
            }
        }
    }

    val RustMathLogo: ImageVector by lazy {
        ImageVector.Builder(
            name = "RustMathLogo",
            defaultWidth = 28.dp,
            defaultHeight = 28.dp,
            viewportWidth = 28f,
            viewportHeight = 28f,
        ).apply {
            path(fill = SolidColor(Color(0xFFB3261E)), pathFillType = PathFillType.NonZero) {
                moveTo(6f, 2f)
                lineTo(22f, 2f)
                curveTo(24.2f, 2f, 26f, 3.8f, 26f, 6f)
                lineTo(26f, 22f)
                curveTo(26f, 24.2f, 24.2f, 26f, 22f, 26f)
                lineTo(6f, 26f)
                curveTo(3.8f, 26f, 2f, 24.2f, 2f, 22f)
                lineTo(2f, 6f)
                curveTo(2f, 3.8f, 3.8f, 2f, 6f, 2f)
                close()
            }
            path(
                stroke = SolidColor(Color.White),
                strokeLineWidth = 2.2f,
                strokeLineCap = StrokeCap.Round,
                strokeLineJoin = StrokeJoin.Round,
            ) {
                // Stylized radical + pi mark
                moveTo(6.5f, 14.5f)
                lineTo(9.5f, 19.5f)
                lineTo(13.2f, 9f)
                lineTo(21.5f, 9f)
                moveTo(15.5f, 14f)
                lineTo(20.5f, 19f)
                moveTo(20.5f, 14f)
                lineTo(15.5f, 19f)
            }
        }.build()
    }
}
