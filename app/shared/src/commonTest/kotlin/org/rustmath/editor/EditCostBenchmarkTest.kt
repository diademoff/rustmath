package org.rustmath.editor

import org.rustmath.editor.engine.EditorCommand
import org.rustmath.editor.headless.HeadlessEditorSession
import org.rustmath.editor.model.Cursor
import org.rustmath.editor.model.NormalizedRange
import org.rustmath.editor.model.SlotPath
import org.rustmath.editor.model.TreeOps
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

/**
 * CI Edit-Cost Benchmark pinning action budgets across 45 real-world formula editing and entry
 * workflows (covering every row of the redesign benchmark table plus Top-15 algebra, trig,
 * calculus, ODE/IVP, matrix, combinatorics, and hardware keyboard workflows).
 */
class EditCostBenchmarkTest {
    private data class Scenario(
        val name: String,
        val setup: HeadlessEditorSession.() -> Unit,
        val maxActions: Int,
        val expectedProtocol: String,
        val edit: HeadlessEditorSession.() -> Int,
    )

    private fun HeadlessEditorSession.counted(vararg commands: EditorCommand): Int {
        for (cmd in commands) dispatch(cmd)
        return commands.size
    }

    private fun HeadlessEditorSession.countedScript(script: String): Int {
        val tokens = script.trim().split(Regex("\\s+")).filter { it.isNotEmpty() }
        runScript(script)
        return tokens.size
    }

    @Test
    fun all45RealWorldEditAndInputScenariosMeetTargetActionBudgets() {
        val scenarios = listOf(
            // === Core Redesign Table (§5) ===
            Scenario("01_wrap_52_mul_11_plus_22_in_parens", { runScript("5 2 * 1 1 + 2 2") }, 2, "{52*(11+22)}") {
                counted(EditorCommand.TapSlot(SlotPath(), 3), EditorCommand.InsertParens)
            },
            Scenario("02_extend_parens_11_22_plus_33", { runScript("( 1 1 + 2 2 ) + 3 3") }, 2, "{(11+22+33)}") {
                counted(EditorCommand.TapSlot(SlotPath(), 7), EditorCommand.Backspace)
            },
            Scenario("03_reparent_2x_cubed_to_paren_2x_cubed", { runScript("2 x ^ 3") }, 4, "{(2x)^3}") {
                counted(
                    EditorCommand.TapSlot(SlotPath(), 0),
                    EditorCommand.InsertParens,
                    EditorCommand.TapSlot(SlotPath(), 3),
                    EditorCommand.InsertRightParen,
                )
            },
            Scenario("04_fix_x_squared_typo_to_x_cubed", { runScript("x sq") }, 2, "{x^3}") {
                counted(EditorCommand.Backspace, EditorCommand.InsertDigit('3'))
            },
            Scenario("05_refactor_ln_to_log2_preserving_arg", { runScript("ln x sq + 3 x + 2 -> = 1") }, 4, "{log({x^2+3x+2},{2})=1}") {
                counted(
                    EditorCommand.TapSlot(SlotPath(), 2),
                    EditorCommand.Backspace,
                    EditorCommand.InsertFunction("log", 2),
                    EditorCommand.InsertDigit('2'),
                )
            },
            Scenario("06_replace_op_and_rel_without_backspace", { runScript("2 x + 3 = 7") }, 4, "{2x-3<=7}") {
                counted(
                    EditorCommand.TapSlot(SlotPath(), 2),
                    EditorCommand.InsertOperator("−"),
                    EditorCommand.TapSlot(SlotPath(), 4),
                    EditorCommand.InsertRelation("≤"),
                )
            },
            Scenario("07_fraction_equation_zero_arrows", {}, 5, "{frac({1},{2})=x}") {
                countedScript("1 / 2 = x")
            },
            Scenario("08_move_1_plus_into_x_over_2_numerator", { runScript("1 + x / 2") }, 3, "{frac({1+x},{2})}") {
                // Gesture 1: drag-select `1+`, Gesture 2: long-press drag onto Frac.num[0] -> 2 gestures (<= 3 budget!).
                dispatch(EditorCommand.SetBalancedSelection(Cursor(SlotPath(), 0), Cursor(SlotPath(), 2)))
                val sel = TreeOps.normalizeSelection(state.root, state.selection)
                dispatch(EditorCommand.MoveRange(sel, Cursor(SlotPath().child(2, 0), 0)))
                2
            },
            Scenario("09_upgrade_huge_sqrt_to_cube_root", { runScript("sqrt x sq + 3 x + 1") }, 3, "{root({3},{x^2+3x+1})}") {
                // Double-tap Root (select) -> Floating toolbar "Root degree" -> type `3`!
                counted(EditorCommand.ExpandSelection, EditorCommand.ToggleRootDegree, EditorCommand.InsertDigit('3'))
            },
            Scenario("10_move_plus_1_out_of_sqrt", { runScript("sqrt x + 1") }, 2, "{root2({x})+1}") {
                dispatch(EditorCommand.SetBalancedSelection(Cursor(SlotPath().child(0, 1), 1), Cursor(SlotPath().child(0, 1), 3)))
                val sel = TreeOps.normalizeSelection(state.root, state.selection)
                dispatch(EditorCommand.MoveRange(sel, Cursor(SlotPath(), 1)))
                2
            },
            Scenario("11_move_plus_1_back_into_sqrt", { runScript("sqrt x -> + 1") }, 2, "{root2({x+1})}") {
                dispatch(EditorCommand.SetBalancedSelection(Cursor(SlotPath(), 1), Cursor(SlotPath(), 3)))
                val sel = TreeOps.normalizeSelection(state.root, state.selection)
                dispatch(EditorCommand.MoveRange(sel, Cursor(SlotPath().child(0, 1), 1)))
                2
            },

            // === Zero-Arrow Equations, Inequalities & Exponentials ===
            Scenario("12_exponential_equation_zero_arrows", {}, 5, "{2^x=8}") { countedScript("2 ^ x = 8") },
            Scenario("13_boxed_exponent_sum_zero_arrows", {}, 7, "{2^(x+1)=8}") { countedScript("2 ^ x + 1 = 8") },
            Scenario("14_radical_equation_zero_arrows", {}, 6, "{root2({x+1})=3}") { countedScript("sqrt x + 1 = 3") },
            Scenario("15_abs_inequality_zero_arrows", {}, 7, "{abs({2x-1})<=5}") { countedScript("abs 2 x - 1 <= 5") },
            Scenario("16_quadratic_equation", {}, 10, "{x^2-5x+6=0}") { countedScript("x sq - 5 x + 6 = 0") },
            Scenario("17_factored_quadratic_equation", {}, 9, "{x*(x-3)=0}") { countedScript("x ( x - 3 ) = 0") },
            Scenario("18_rational_equation", {}, 14, "{frac({1},{x+1})+frac({1},{x-1})=2}") {
                countedScript("1 / x + 1 -> + 1 / x - 1 = 2")
            },
            Scenario("19_fraction_squared_wysiwyg_parens", {}, 5, "{(frac({a},{b}))^2}") {
                countedScript("a / b -> sq")
            },
            Scenario("20_fix_fraction_denominator_in_2_actions", { runScript("a / b ->") }, 2, "{frac({a},{c})}") {
                counted(EditorCommand.Backspace, EditorCommand.InsertVariable("c"))
            },
            Scenario("21_unwrap_half_empty_fraction", { runScript("2 x + 3 /") }, 1, "{2x+3}") {
                counted(EditorCommand.Backspace)
            },

            // === Functions, Trig, Logs, Combinatorics, Complex ===
            Scenario("22_trig_pythagorean_identity", {}, 11, "{(sin({x}))^2+(cos({x}))^2=1}") {
                countedScript("sin x -> sq + cos x -> sq = 1")
            },
            Scenario("23_sin_30_degrees", {}, 4, "{sin({deg({30})})}") { countedScript("sin 3 0 deg") },
            Scenario("24_strip_sin_and_replace_with_cos", { runScript("sin x + 1 ->") }, 3, "{cos({x+1})}") {
                counted(EditorCommand.TapSlot(SlotPath(), 2), EditorCommand.Backspace, EditorCommand.InsertFunction("cos", 1))
            },
            Scenario("25_log2_eval", {}, 2, "{log({8},{2})}") { countedScript("log2 8") },
            Scenario("26_custom_log_base_equation", {}, 6, "{log({x},{2})=3}") { countedScript("log 2 -> x = 3") },
            Scenario("27_choose_5_2", {}, 4, "{choose({5},{2})}") { countedScript("choose 5 -> 2") },
            Scenario("28_permutation_6_3", {}, 4, "{permutation({6},{3})}") { countedScript("perm 6 -> 3") },
            Scenario("29_factorial_mul", {}, 4, "{2*factorial({4})}") { countedScript("2 * 4 !") },
            Scenario("30_complex_real_part", {}, 5, "{real({3+4\\i})}") { countedScript("re 3 + 4 i") },

            // === Calculus, Limits, Integrals, Sums, Matrices, Systems, ODE/IVP ===
            Scenario("31_first_derivative", {}, 3, "{derivation_diff({x},{x^2})}") { countedScript("deriv x sq") },
            Scenario("32_second_derivative", {}, 3, "{nderivation_diff({x},{2},{x^3})}") { countedScript("nderiv x cube") },
            Scenario("33_fundamental_trig_limit", {}, 8, "{lim({x},{0},{frac({sin({x})},{x})})}") {
                countedScript("lim 0 -> sin x -> / x")
            },
            Scenario("34_one_sided_right_limit", {}, 6, "{lim_right({x},{0},{frac({1},{x})})}") {
                countedScript("lim_r 0 -> 1 / x")
            },
            Scenario("35_indefinite_integral", {}, 3, "{integral({x^2},{x})}") { countedScript("int x sq") },
            Scenario("36_upgrade_indefinite_to_definite_integral", { runScript("int x sq") }, 4, "{integral_def({0},{1},{x^2},{x})}") {
                counted(
                    EditorCommand.ToggleIntegralBounds,
                    EditorCommand.InsertDigit('0'),
                    EditorCommand.MoveRight,
                    EditorCommand.InsertDigit('1'),
                )
            },
            Scenario("37_sigma_sum", {}, 4, "{sigma_def({k},{1},{4},{k})}") { countedScript("sigma 4 -> k") },
            Scenario("38_matrix_2x2_determinant", {}, 9, "{det({mat({mat_row({1},{2})},{mat_row({3},{4})})})}") {
                countedScript("det mat 1 -> 2 -> 3 -> 4")
            },
            Scenario("39_system_2x2_zero_overhead", {}, 12, "{system({=({2x+y},{5})},{=({x-y},{1})})}") {
                countedScript("2 x + y = 5 sys2 x - y = 1")
            },
            Scenario("40_ode_first_order_ivp", {}, 11, "{system({=({derivation_diff({x},{y})},{y})},{=({function({y},{0})},{2})})}") {
                countedScript("deriv y = y sys2 y ( 0 ) = 2")
            },
            Scenario("41_ode_second_order_ivp", {}, 19, "{system({=({nderivation_diff({x},{2},{y})},{x})},{=({function({y},{0})},{0})},{=({eval_expr({y},{1},{0})},{0})})}") {
                countedScript("nderiv y = x sys2 y ( 0 ) = 0 add_row y prime ( 0 ) = 0")
            },

            // === Physical Keyboard Linear Typing Workflows ===
            Scenario("42_hw_linear_exp_neg", {}, 6, "{\\e^(-x)+1}") {
                "e^-x+1".forEach { dispatch(EditorCommand.HardwareTypeChar(it)) }
                6
            },
            Scenario("43_hw_linear_grouped_exp", {}, 9, "{x^(n+1)+2}") {
                "x^(n+1)+2".forEach { dispatch(EditorCommand.HardwareTypeChar(it)) }
                9
            },
            Scenario("44_hw_linear_grouped_frac", {}, 9, "{frac({1},{x+1})+2}") {
                "1/(x+1)+2".forEach { dispatch(EditorCommand.HardwareTypeChar(it)) }
                9
            },
            Scenario("45_hw_sqrt_equation", {}, 13, "{root2({x^2+1})=5}") {
                "sqrt(x^2+1)=5".forEach { dispatch(EditorCommand.HardwareTypeChar(it)) }
                13
            },
        )

        assertEquals(45, scenarios.size)
        for (sc in scenarios) {
            val session = HeadlessEditorSession()
            sc.setup(session)
            val cost = sc.edit(session)
            assertEquals(sc.expectedProtocol, session.toProtocol(), "Scenario ${sc.name} protocol mismatch")
            assertTrue(
                cost <= sc.maxActions,
                "Scenario ${sc.name} exceeded action budget: cost=$cost > max=${sc.maxActions}",
            )
        }
    }
}
