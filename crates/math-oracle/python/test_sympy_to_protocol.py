"""Unit tests for sympy_to_protocol."""

from __future__ import annotations

import unittest

import sympy as sp

from sympy_to_protocol import (
    UnsupportedProtocolExpr,
    ode_to_protocol,
    system_to_protocol,
    to_protocol,
)


class SympyToProtocolTests(unittest.TestCase):
    def test_basic_algebra_and_constants(self) -> None:
        x = sp.Symbol("x")
        self.assertEqual(to_protocol(2 * x + 3), "{2*x+3}")
        self.assertEqual(to_protocol(sp.Rational(3, 5) * x), "{frac({3*x},{5})}")
        self.assertEqual(to_protocol(sp.sqrt(x**2 + 1)), "{root2({x^2+1})}")
        self.assertEqual(to_protocol(sp.cbrt(x + 2)), "{root({3},{x+2})}")
        self.assertEqual(to_protocol(sp.exp(2 * x) + sp.pi), "{\\e^(2*x)+\\pi}")

    def test_log_argument_order(self) -> None:
        x = sp.Symbol("x")
        self.assertEqual(to_protocol(sp.log(x + 1)), "{ln({x+1})}")
        self.assertEqual(to_protocol(sp.log(x + 1, 2, evaluate=False)), "{log({x+1},{2})}")

    def test_calculus_nodes(self) -> None:
        x, k = sp.symbols("x k")
        self.assertEqual(
            to_protocol(sp.Integral(sp.sin(x), x)),
            "{integral({sin({x})},{x})}",
        )
        self.assertEqual(
            to_protocol(sp.Integral(x**2, (x, 0, sp.pi / 2))),
            "{integral_def({0},{frac({\\pi},{2})},{x^2},{x})}",
        )
        self.assertEqual(
            to_protocol(sp.Derivative(x**3, x, 2, evaluate=False)),
            "{nderivation_diff({x},{2},{x^3})}",
        )
        self.assertEqual(
            to_protocol(sp.Limit(sp.sin(x) / x, x, 0, dir="+-")),
            "{lim({x},{0},{frac({sin({x})},{x})})}",
        )
        self.assertEqual(
            to_protocol(sp.Sum(1 / k**2, (k, 1, sp.oo))),
            "{sigma_def({k},{1},{\\infty},{frac({1},{k^2})})}",
        )

    def test_ode_and_system(self) -> None:
        x, y_sym = sp.symbols("x y")
        y = sp.Function("y")
        ode = sp.Derivative(y(x), x) + 2 * x * y(x) - x * sp.exp(-(x**2))
        proto = ode_to_protocol(ode)
        self.assertIn("derivation_diff({x},{y})", proto)
        self.assertTrue(proto.endswith("=0}"))

        sys_proto = system_to_protocol([sp.Eq(x + y_sym, 5), sp.Eq(x - y_sym, 1)])
        self.assertEqual(sys_proto, "system({=({x+y},{5})},{=({x-y},{1})})")

    def test_rejects_unsupported_nodes(self) -> None:
        x = sp.Symbol("x")
        f = sp.Function("f")
        with self.assertRaises(UnsupportedProtocolExpr):
            to_protocol(f(x))
        with self.assertRaises(UnsupportedProtocolExpr):
            to_protocol(sp.Symbol("alpha") + 1)
        with self.assertRaises(UnsupportedProtocolExpr):
            to_protocol(sp.erf(x))
        with self.assertRaises(UnsupportedProtocolExpr):
            to_protocol(sp.floor(x))

    def test_import_external_tight_binding_latex(self) -> None:
        from import_external import _parse_latex_expr

        expr = _parse_latex_expr(r"\lg 4 + \lg 25")
        self.assertIsNotNone(expr)
        self.assertEqual(to_protocol(expr), "{log({4},{10})+log({25},{10})}")

        chain = _parse_latex_expr(r"\log_{3} 5 \cdot \log_{5} 6 \cdot \log_{6} 9")
        self.assertIsNotNone(chain)
        self.assertEqual(
            to_protocol(chain),
            "{log({5},{3})*log({6},{5})*log({9},{6})}",
        )

        trig = _parse_latex_expr(r"\sqrt{3}\tan 30^{\circ} + \sqrt{8}")
        self.assertIsNotNone(trig)
        self.assertIn("tan({frac({30*\\pi},{180})})", to_protocol(trig))


if __name__ == "__main__":
    unittest.main()
