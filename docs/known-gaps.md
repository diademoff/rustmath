# Capability and migration ledger

This page records operational scope. [Release criteria](../ROADMAP.md)
describe the destination. An operation is available to a client only when
the corresponding implementation and its tests are present.

## Baseline

The pre-transfer tree at `6a628c8a` contains 1,396 Rust sources in
`math-core/src` with 422,668 lines. Of these, 704 files belong to search
and 565 to trace verification. The independent `math-cert/src` contains
60 files with 13,452 lines. Counts include module declarations, comments
and tests inside those directories. The two verification counts measure
different trust boundaries.

The current [independent checker](CERTIFICATES.md#checker-isolation)
now builds without the historical schema and route implementations.
Those remain in `math-cert-legacy` for the older certificate fixtures.
See the [source inventory](MEASUREMENTS.md#checker-isolation) for counts.

The legacy real-order adapter now uses the native real cover for
both inequalities and univariate real equations with sums, quotients,
same-base fractional powers and nested square roots when the necessary
answer boundaries are rational or quadratic. For equations, membership
is reported via
canonical `IntervalSet` unions (using closed point intervals `[r, r]`
without claiming algebraic multiplicity) or `NoSolution`. Higher-degree
algebraic cuts can occur internally; boundaries that require nested
degree-4 surds or unsplit quartics remain outside the legacy
quadratic-surd formatter even when the native cover isolates them.
A chart that would need an unrepresentable point may be absent. The
native interface retains its exact root isolators. A logarithmic
substitution in a legacy trace can carry the cover for its inner
inequality. Direct comparisons of logarithms preserve zero divisors
and unit-base exclusions. A constant logarithmic level can also be
lifted when the threshold has an exact legacy representation.
Substitution and recovery of that level still rely on the legacy
trace verifier.

Real order also includes [products and quotients of logarithms](RUST_API.md#logarithmic-comparisons)
with algebraic arguments and variable bases. Comparison after cancellation
requires at most one logarithmic factor on each side with a rational
relative coefficient. Unrelated bases with unrelated arguments and
general transcendental levels remain open.

[Power relations](CERTIFICATES.md#relations-between-powers) can align
variable bases, including `log_(x³)(x⁵) + log_(x⁵)(x³) = 34/15`
on `(0,1) ∪ (1,∞)`. The candidate powers are bounded by 16 and
the primitive-base shift by 64. Products and powers must still fit
the algebraic degree and coefficient budgets. Equalities confined
to isolated points need not follow from a rational function identity.

For [polynomials of a logarithm or an exponential](CERTIFICATES.md#checked-root-coordinates)
the level rule needs every relevant root in the supported coordinates.
For example `(2+√2)^x = 2+√2` now has the single solution `1`. The
positive conjugate `2−√2` does not require a separate level. Using
that conjugate as the target instead would require a nonintegral
exponent outside this rule. The integer search for quadratic powers
extends to magnitude 16 in the normalized base.

For rational bases, a root between consecutive powers can be
excluded from the exponent image by [checked endpoint bounds](CERTIFICATES.md#checked-root-coordinates).
For example `(1/2)^(x²−2) ≤ 4 < 6`. The test allows one distinct
root of odd multiplicity per open interval between powers. It cannot
locate an interior threshold that the exponent might attain. If a
denominator might vanish there, the solver must also decline a
cancellation that would erase the hole.

For [sums of positive powers](CERTIFICATES.md#sums-of-positive-powers)
the common-coordinate rule handles up to nine collected terms,
a slope denominator LCM up to 16, integral shifts of magnitude at
most 32 and a compressed polynomial degree up to 16. Partial sums
give a sufficient sign test at zero and at rational levels with
rational powers of the base ratios. Even a strictly positive sum
can fail this test. For `1 − 3·2^t/2 + 3^t`, at zero neither order
passes, so no translation can make both orders pass. The search uses
reduced denominators up to 16 and powers fitting 256 bits. Conversion
to a common exponent can still fail, including for large slopes.
A zero with mixed partial sums does not certify either side. For
example `5·2^x + 5^x − 5·3^x` vanishes at both 1 and 2.
Simplifying `2^(log_2 x)` to `x` can also hide a joint exponent.
A positive root of the reduced polynomial may correspond to an
unrepresentable logarithmic cut. For example
`2^x + 6^x − 18^x = 0` has the real solution
`log_3((1 + √5)/2)`. An incomplete level list cannot certify absence
of solutions.

A quotient of finite sums may be compared with an algebraic term
or a single exponential monomial when the new numerator and the
original denominator both have provable signs. Arbitrary sums of
quotients need further rules. A product such as `x log_2(7)` in an
exponent can be regrouped when the inner power is a checked positive
constant. A varying inner base can still require a different proof.

## Implemented library layers

- `math-kernel` stores immutable interned expressions, separate occurrence paths,
  context snapshots and per-request work limits. Memory charges are estimates
  of allocation volume. The library cannot enforce a process-wide memory cap.
- `math-parse` implements the [LaTeX subset](LATEX.md). The parser retains
  occurrence spans and checks round trips. Formula recognition does not imply
  an operation can evaluate or prove the result. Unresolved ambiguities return
  diagnostics. The historical editor has its own import path until transfer.
- `math-algebra` reduces univariate rational expressions with explicit holes,
  differentiates rational functions and constructs real sign partitions.
  It can propose the boundaries needed by rational comparisons, absolute
  values, [rational powers](RUST_API.md#rational-powers) of rational
  functions and [same-base fractional powers](CERTIFICATES.md#same-base-fractional-powers)
  of a single rational base `H(x)` (including mixed indices up to common
  index 16, branch degree up to 16, reciprocals, Möbius or polynomial
  plain-term embedding and logarithmic operands). The real certificate
  format is version 3. Projections carry exact divisibility and root
  separation evidence. High-degree substitutions and close image roots
  can exhaust the arithmetic budget. A rejected or incomplete witness
  cannot establish a solution. [Arithmetic with square roots](RUST_API.md#arithmetic-with-square-roots)
  can also combine up to six quadratic generators, and power-of-two
  same-base expressions promote into that tower when needed. General
  rational composition for nonlinear bases with nonconstant denominators
  and sums of unrelated higher-index roots remain outside this route. The absolute
  numerator and denominator of a reduced
  exponent and of its accumulated magnitude must fit `u32`. Materialized
  powers and comparisons must fit the polynomial and arithmetic limits.
  An isolated
  real root is described by a square-free polynomial and rational bracket.
  The [native API](RUST_API.md#exact-real-solutions) compares exact real
  algebraic values, refines bounds and locates them on checked partitions.
  Rational roots of polynomials of arbitrary degree are reconstructed by
  [grid search](CERTIFICATES.md#rational-points-in-an-isolator).
  `Poly::split_rational` extracts all linear factors with multiplicity.
  It retains the leading coefficient in the remaining polynomial, which
  can contain reducible factors of higher degree. The operation rejects
  the zero polynomial and fails on resource exhaustion. Large intermediate
  coefficients can exhaust a budget even when an answer is small.
  Over `Q(x)`, [linear extraction](ALGEBRA.md#complete-linear-splitting-over-a-rational-parameter)
  recovers all rational graph factors and the exact bivariate residual.
  That residual can have real points and split in the other coordinate.
  Search alone gives no verdict. Free parameters, sums of unrelated
  cube roots and variable exponents generally need other methods.

- [Quadratic constants](CERTIFICATES.md#quadratic-constants) used as bases
  and coefficients require bounded proposals from the producer. This
  route verifies constant rational functions of a square root and
  constant radical towers on the entire checked line. It cannot replace
  an expression with a hole by a total constant. Distinct presentations
  of the same quadratic field can require a different proposal. The
  common-generator route requires a reduced pair of powers at most
  16 for the normalized bases. Polynomial and exponent bounds also
  apply after substitution. Failure to align two bases proves nothing
  about their order or multiplicative independence.

- [Finite plane projection](ALGEBRA.md#finite-projection-of-plane-systems)
  handles any number of rational polynomial rows with a finite set of
  first coordinates over the complex numbers. Each specialized gcd can
  have several or no real roots. A common curve can have finitely many
  real points even when this complex projection is infinite. This
  producer result alone carries no certification.

- [Polynomial matrix reduction](ALGEBRA.md#polynomial-matrices-over-a-parameter)
  computes rank changes over one parameter and solves for pivot columns
  outside a selected minor's zeros. The legacy linear system and matrix
  rank paths use exact polynomial specialization at exceptional values,
  including irrational ones. A component can describe several roots.
  Only the one-parameter polynomial route has this generalization.
  The legacy limits on polynomial expressions, minors and branches still
  apply. The trace checker must confirm every branch independently.

- [Column elimination](ALGEBRA.md#column-elimination) in `math-algebra`
  builds candidate affine solutions and contradiction witnesses for
  rectangular rational systems. It has no fixed dimension limit. The
  solver on its own cannot confer certification. `math-cert::linear` checks
  the original affine system, pivot minor and free coordinates or a
  separator. The [native API](RUST_API.md#rectangular-affine-systems) and
  [service](PROTOCOL.md#linear-systems) accept an ordered list of unknowns.
  This route excludes nonlinear intermediates, symbolic coefficients and
  extra premises. A [projected question](RUST_API.md#projected-questions)
  can use a nonlinear predicate, a rational objective and extra premises
  on a line, a point, a union of rational graphs or a
  [finite plane intersection](ALGEBRA.md#separating-linear-coordinates).
  The last route takes polynomial equations and requires a finite
  complex zero set. A curve with only finitely many real points
  may still require a different proof. Projection and substitution
  can increase degrees and exhaust the caller's budget.
  Graph bindings may use direct
  assignments, groups of equations linear in the next coordinate or a
  polynomial that splits into [rational graphs in either orientation](ALGEBRA.md#products-in-two-orientations).
  A [final block](ALGEBRA.md#simultaneous-linear-equations-on-a-graph)
  can bind several unknowns simultaneously. This requires full column
  rank over the rational function field. At a compatible exceptional
  parameter the current planner handles rank loss of at most one.
  A repeated factor contributes one graph. Shared intersections are assigned to one chart. At an
  isolated rational parameter where all selected coefficients vanish,
  a new chart can use the next variable as its free coordinate. These
  splits may nest. The planner prefers a single chart and uses a greedy
  binding order on each axis. Among polynomial plans it tries smaller
  interpolation grids first. A divisor depending on the new coordinate,
  a remaining nonlinear factor, an irrational free fiber or several
  free parameters in one chart can prevent projection. Free fibers require
  rational point witnesses on the cut grid. Intersections of regular
  graphs can be irrational. A line with a free parameter and an
  irrational constant coordinate may lie outside this representation.
  For example, `(x−2)(u−1)=0` and `(y−x²)(x−y²)=0` allow arbitrary
  `u` at `x=2` and `y=±√2`. The planner can miss a valid order.
  This route does not yet offer variation tables or derivatives. Standalone
  Lean 4 export is available for checked rectangular affine systems via
  `CheckedLinear::export_lean`, while projected section systems remain open.

- `math-cert::real::parametric` independently replays
  [one-parameter real algebraic decomposition](CERTIFICATES.md#version-1-parametric-real-algebraic-decomposition)
  and quantifier elimination (`cells`, `exists`, `forall`, `exists_unique`) for
  bivariate rational predicates with constant integer exponents via explicit
  Collins–Bézout delineability witnesses and dynamic-evaluation algebraic fibers
  over irrational critical parameter points. The
  [native API](RUST_API.md#parametric-decomposition-and-quantifiers) and
  [`math-mcp` `parametric` tool](PROTOCOL.md#parametric-decomposition-and-quantifiers)
  expose explicit parameter cells, fiber summaries, structural degeneracies and
  independent certificate replay. Multi-parameter real algebraic decomposition,
  radical or transcendental parameter expressions, and standalone Lean export
  for parametric decomposition remain open.

- `math-cert::real` independently replays sign tables for the supported
  univariate fragment. Claim binding includes mode, assumptions and domain.
  Standalone Lean 4 proofs are available for a subset of ordered-field
  claims with rational endpoints. Tactic success must be checked on the
  concrete file. See [certificate scope](CERTIFICATES.md) for proof boundaries.
- `rustmath` exposes the [native library](RUST_API.md) for checked real
  solutions, signs, equivalence, implication and counterexamples. A single
  free real variable is supported by this route. General nonlinear systems,
  nonalgebraic functions and general operations on radicals remain outside it.
  The checked calculus route handles derivatives of univariate rational
  expressions, including cancellations, poles and negative exponents.
  [Exact substitution](RUST_API.md#exact-values-by-substitution) takes
  a rational or a selected algebraic point. [Rational analysis](RUST_API.md#rational-function-analysis)
  gives a joint table with derivative signs, holes, poles and polynomial
  behavior at infinity. The library projects local extrema and connected
  variation intervals from it. [Global bounds](RUST_API.md#global-bounds)
  include exact infima, suprema and full sets of optimizers on the same
  rational fragment. General multivariate optimization remains open.
- [Derivation review](PROTOCOL.md#checking-branch-coverage-on-a-system)
  works on the same one-parameter sections. Corrections can add or remove
  individual boundary points by their full coordinates. An entire lost
  interval may have a witness without a proposed edit. A guarded scalar
  rewrite checks the domain across all components before using the guards.
  [Whole derivation replay](CERTIFICATES.md#whole-derivation-replay)
  composes independently checked leaves using the Rust graph interpreter.
  There is no separate formal proof of this composition yet.

- The [program interpreter](LATEX.md) supports captured and delayed
  definitions, lexical closures, local bindings, strict lists, composition,
  mapping, first-order structural replacement and bounded recursion. Branches require closed rational
  comparisons. Function previews are scoped. Proofs cover expanded
  mathematical statements. A certificate for program evaluation itself
  remains open. The [local server](PROTOCOL.md) shares this implementation.

- `math-tutor` derives real affine and quadratic equations over rational
  coefficients (including completing the square, quadratic surd roots,
  double roots, negative discriminants and cancelled quadratic terms).
  It checks the original answer in both preview and full presentations.
  The full path also verifies each proposed operation and samples both
  sides with exact rational coordinates, vertices and exact rational
  intersections. Division by a variable with excluded inputs needs a
  separate guarded method.
- The visual editor sends an unambiguous single equality with ordinary
  letters, decimals, groups, arithmetic and stacked fractions to this
  lesson in school LaTeX. The eight locales have structured operands,
  reasons and a conclusion. The chart samples both sides and marks a
  unique intersection. If the screen projection loses a distinction
  between lines, the exact answer remains available without the chart.
  Other input forms, explicit modes and mixed-number output still use
  the earlier application path. Only an unsupported family can trigger
  a retry after dispatch. Invalid input, exhausted budgets and failed
  proofs remain terminal.

## Transfer inventory

| Area | Existing consumer | Required evidence to retire the existing route |
| --- | --- | --- |
| Syntax and editing | Kotlin import, keyboard protocol and editor conversion | Rust LaTeX round trips, editor occurrence mapping, incomplete input handled locally |
| Expression storage and limits | Closed `math-core` expression and topic types | Open immutable graph, bounded calls, context isolation and occurrence-specific rewrites |
| Identities and rational functions | Canonicalizers, substitutions and sign charts | Exact identity, holes retained after cancellation, singular denominators and counterexamples |
| Real equations | Linear, quadratic and root-filter dispatch | Complete roots and exclusions, degenerate coefficients, branch coverage |
| Univariate inequalities | Rational, radical and logarithmic methods | Checked sign cells including isolated and forbidden points, nested domains |
| Systems and parameters | Specialized dispatch in search and trace replay | Shared elimination, exact algebraic numbers and exhaustive parameter cells |
| Calculus, matrices, trigonometry and other topics | Topic-specific v4 methods | Mathematical preconditions, corresponding evidence, measured cost and migrated clients |
| Proof replay | Trace checker plus standalone v1 certificates | Explicit expected claims, small composable primitives, corrupted evidence rejected |
| Teaching | `math-steps`, `math-ffi`, Android and Desktop | An end-to-end topic, all supported locales, visualization, accessibility and screenshot checks |

The old univariate factorizer now uses the common rational linear split
and square-free decomposition. The remaining bounded heuristics can split
some higher-degree factors. A residual polynomial is not guaranteed to be
irreducible. Several parameter and area methods share the same real cuts.
A partial list may be used for candidate generation. Full cuts require
exact substitution, distinct values in order and an independent count of
all distinct real roots. A polynomial with an unsupported real root
therefore cannot yield a complete chart by dropping that root.

Trace replay reconstructs rational candidates separately from the solver.
It evaluates Sturm variations on the grid given by the primitive leading
coefficient. The legacy checker stops after 4,096 grid probes. It checks
linear factors by substitution and exact division, and retains unresolved
cofactors. This is a separate algorithm from version 2 independent replay
in `math-cert`. A successful old trace keeps the `Verified` designation.

For a quadratic equation in `t = log_b(x)`, the trace solver can
collect positive products `c b^P(t)`, including real powers of positive
products and sums whose exponents differ by small integers. At least
one original logarithm must force `x > 0`. The argument must reduce to
`b^m x` and its base to `b^n`, with exact rational `m,n` and `n ≠ 0`.
The search for a rational logarithm uses roots through degree 16 and
integer powers through 64. This coordinate uses at most 96 input nodes
and depth 18. Unsupported domains and higher degrees need a separate
route. For two products the reduced polynomial is
`P−Q−log_b(d/c)`. The exponential and the inverse logarithm have
nonzero derivatives, so the lift retains each root's multiplicity.
The trace solver and verifier share the coordinate grammar. The
verifier checks the reduced roots by counting and verifies the
multiplicities and the entire inverse image. This is trace evidence.

In real equations with products of positive rational powers, the trace
solver collects like products and compares the exponents of each prime.
If they are rational multiples of one nonzero reference function `f`,
the equation reduces to `f = 0` on its original domain. Clearing the
multipliers' denominators leaves a nonzero valuation at the reference
prime, so the resulting common base cannot equal one. This argument
does not determine the direction of an inequality. The trace checker
groups the original signed terms independently and checks polynomial
cross products. Completeness requires all real roots and multiplicities
after excluding intrinsic poles. The route can decline unsupported
factorizations, nonproportional exponents and identities. The separate
linear logarithm reduction requires a logarithm of the variable itself
before using its positivity. A logarithm of a square alone allows
negative inputs.

For inequalities, a separate trace can propose a single symbolic cut
`y ⋚ log_B(C)` with rational `B > 1` and `C > 0`. For positive power
products `L, R` it finds a coordinate `y = (x−h)^n` of degree one
through eight. The checker verifies `(L/R)^s C = B^y` on the original
expression by checking that the polynomial exponent of every prime
in the quotient vanishes. It descends through products, powers with
total polynomial exponents and positive roots. It rejects nonpositive
factors, including any that could cancel in the quotient. A negative
integer `s` reverses the order. The sign of `C−1` and parity of `n`
determine the number and order of all preimages.

For a signed sum of logarithms, the log arguments must be the target
itself and the original domain must require `x > 0`. After reversing
bases below one, the two distinct rational bases are `g,h > 1`.
For `s(L−R) = p log_g(x) + q log_h(x) − d`, multiplication by `ln h`
gives `y ln B − ln C` with `y = log_g(x)`, `B = h^p g^q` and `C = h^d`.
Replay checks the exact powers and both interval boundaries. Both
routes limit `|s|` to 16. A combined base of one, exhausted rational
arithmetic or an unsupported factorization can leave the trace
undecided. This proof supplies a verified trace only. Standalone
real-line certificates still require algebraic endpoints.

Nonlinear homogeneous exponential inequalities use the same
real-order route as other power sums. It must account for the original
domain even if the common nonzero factor or an exponent cancels. A
level between two adjacent powers can be skipped only with a proof
that the exponent avoids the open gap. A level with an unsupported
preimage can still leave this route undecided. The affine fraction
solver remains available for symbolic logarithmic endpoints.

Two homogeneous forms of equal degree 2 through 8 with a nonzero
right side now share [one direction reduction](ALGEBRA.md#real-scales-of-binary-forms).
It replaces the separate symmetric cubic, quartic difference and
paired monomial rules and their matching verifiers. It requires a finite
projection and exact representable slopes and real coordinates. Failure
to extract a real scale leaves this route undecided. Two zero right
sides and a common curve require other methods.

For [signed monomial systems](ALGEBRA.md#signed-monomial-coordinates)
the legacy engine can compress the full polynomial supports before
projection. The reduction needs monomial denominators, two active
coordinates and a proved finite real solution of the smaller system.
It retains each original zero exclusion. Every admissible lift must
be representable as a rational or quadratic radical, with at most
eight distinct pairs on this route. A missing radical representation
does not prove an empty fiber.

[Real fibers of two rational equations](ALGEBRA.md#real-fibers-of-two-rational-equations)
replace a second determinant producer and the attempt to solve just
one specialized equation. The legacy output still needs all admissible
points in its quadratic-radical vocabulary. The projection, the common
rational factor and the square-free norm must fit its polynomial
bounds. A missing representation, budget exhaustion or a vertical
component with admissible points can leave the question open.

Four legacy paths for parameter extrema now share a polynomial projection.
A system can determine one coordinate by a linear pivot and leave a
quadratic in the other. Both pivot coefficients must be nonzero constants.
An explicit quadratic root pair includes multiplicities. One square root
in its coefficients is supported when the projected discriminant and
objective reduce to polynomials. Its radicand must remain nonnegative.
All additional comparisons must involve the parameter alone. Search
reduces the objective modulo the quadratic and replay substitutes the
quadratic formula independently. A dependence on the choice of branch
blocks this method. An optimizer set includes all ties and preserves
excluded points. A missing extremum does not become an attained value
just because a finite one-sided limit exists.

A second group of legacy extrema now shares the same one-dimensional
search and bound checks. For a polynomial over two coordinates, a
single equality can define a union of polynomial graphs in
[either orientation](ALGEBRA.md#products-in-two-orientations).
Expanded products are supported. Any remaining factor must be a nonzero
constant or univariate with no real roots. All other relations are
checked on every graph, including strict restrictions and excluded
points. A positive multiple of an absolute polynomial is supported on
these graphs. A second route covers intervals between polynomial bounds
and a quadratic objective in the eliminated coordinate, with constant
quadratic coefficient. Endpoint and vertex checks must also exclude
adverse unbounded rays. The returned point establishes attainment.
The point alone cannot establish global optimality. This scalar result
does not enumerate all optimizers.

Both routes require the original polynomials to be total and the
univariate cuts to be representable and complete. A failed component
or an unattained best limit cannot justify a maximum or minimum.
Unrestricted auxiliary substitutions and numerical sampling of tangent
objectives no longer establish a proof. These historical traces use
`Verified`. See the [measurements](MEASUREMENTS.md#planar-extrema).

For legacy analytic extrema, the harmonic route covers one frequency
with a linear drift on closed intervals with rational multiples of π
as endpoints. It needs exact phase values and decidable comparisons.
A finite optimizer list is limited to 128 terms per progression.
The radical tangent check requires a strictly positive quadratic with
positive leading coefficient under the square root and an affine
remainder. The exponential route needs a common positive rational
base after scaling and must fit the legacy polynomial degree limit.
Unknown domains, missing witnesses and unresolved root filters can
prevent a result. See the [regressions and generated checks](MEASUREMENTS.md#analytic-extrema-in-the-legacy-engine).

The legacy [signed power reduction](MEASUREMENTS.md#signed-rational-powers-in-the-legacy-engine)
requires a nonconstant polynomial base and a rational level. It can
lift a quadratic level through a shifted quadratic or a scaled power
plus a constant. For more general polynomials a rational level and
complete real root extraction are required. If the reduced level is
irrational, other methods may still apply. A failed extraction cannot
certify emptiness. Direct contradictions from the range of a principal
root allow its sign restriction to be implicit. Reciprocal exclusions
must be retained.

For legacy `gcd` and `lcm`, a bare variable and an integer such as
`gcd(x, 6)` leave the ring ambiguous. Choose `PolyStandard` explicitly
for the polynomial ring over the integers. Automatic dispatch requires
a compound symbolic argument to select polynomial arithmetic.
`ArithmeticStandard` does not infer a polynomial interpretation.

### Legacy numeric evidence

A finite sample can detect a bad witness. It cannot establish an empty
real domain or an exhaustive set of roots. Extended trigonometric and
mixed logarithmic searches now require exact exclusions. The checker
can use interval signs of domain constraints, bounds with an exact
contact point, and affine contradictions over the range of sine and
cosine. When an exact exclusion is unavailable, the search can decline
the problem. A numerical witness may still be inaccurate near poles
and multiple roots. It carries `Numeric` evidence.

An exact coverage test also applies to polynomial relations in `x`
and one strictly monotone graph `u = f(x)`. It currently recognizes a
logarithm of an affine argument or a constant base raised to an affine
power. Both graph coordinates of each candidate must be rational.
At `(r,f(r))` the checker extracts the lowest homogeneous part `H` of
the translated polynomial. It requires exact division by `H` and one
coefficient sign after orienting the second variable by the sign `s`
of the derivative. Along the graph the factor is
`(x−r)^d H(1,s k)`, where `k` is the positive absolute secant slope.
Its limit at the candidate is `|f′(r)| > 0`. This proves one zero of
order `d`. A final nonzero constant quotient proves completeness.
Translation has a separate expansion guard. Failure to factor this
way gives no conclusion.

For initial values involving closed circular angles, the verifier
uses its own exact angle table. The original equation in the integration
constant remains in the proof. The differential equation still carries
its restrictions away from the initial point.

`SoundOnly` restricts the claim to the listed values. Its confidence
describes how those values were checked. Intersecting such a set with
bounds or evaluating a function on its elements preserves the restriction.
An empty selection cannot justify `NoSolution`. The historical interval
answer types still lack an explicit field for completeness. Treat
numerical intervals and parameter samples as exploratory output.
See [candidate measurements](MEASUREMENTS.md#exclusion-and-candidate-coverage-in-the-legacy-engine).

The current application, comparison tools and historical test fixtures still depend on
`math-core`. Its internal command-line test driver is outside the v5 API.
The [v4 gap inventory](known-gaps-v4.md) documents its algorithm limits and
historic differential runs. Those results do not establish coverage of the
new path.

## Test interpretation

The external books are evaluation inputs. Retain the original LaTeX and
compare with independently established expected mathematics. Count syntax
ambiguities, unsupported families and invalid answers separately. Agreement
with an older binary measures behavior change. It cannot certify correctness.

An important regression is `log₂(log₄⁄₃(log₂ x)) < 0`. The correct interval
is `(2, ∛16)`. The old lower endpoint of one admitted values outside the
original domain. Another is `(x²−1)/(x−1) = x+1`. The excluded point at one
must survive reduction to an identity.
