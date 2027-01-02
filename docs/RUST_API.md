# Native Rust library

Use the `rustmath` workspace crate. The API is in development. All mathematical
text, including variable names and assumptions, uses the [LaTeX subset](LATEX.md).

```rust
use rustmath::{Goal, Query, Result, Session, Status};

fn check() -> Result<()> {
    let session = Session::default();
    let mut budget = session.budget();
    let claim = Query::compare(Goal::Solutions, "x^2=x", "x=1");
    let checked = session.run(claim, &mut budget)?;
    assert_eq!(checked.conclusion().status, Status::Disproved);
    assert_eq!(checked.conclusion().lost.as_deref(), Some(r"\{0\}"));

    let proof = checked.export(&mut budget)?;
    let again = session.verify_certificate(claim, &proof, &mut budget)?;
    assert_eq!(again, checked);

    let child = session.assuming(r"x\ne 0", &mut budget)?;
    assert_eq!(child.run(claim, &mut budget)?.conclusion().status, Status::Certified);
    Ok(())
}
# check()?;
# Ok::<(), rustmath::Error>(())
```

## Choosing a question

| Request | Claim checked over real numbers |
| --- | --- |
| `session.solve_linear(p, vars, budget)` | Complete real affine space or a checked contradiction |
| `session.decompose_parameter(p, a, x, q, budget)` | Exhaustive parameter cells, degeneracies and quantifier regions (`cells`, `exists`, `forall`, `exists_unique`) |
| `session.solve(p, budget)` | All true points of a predicate, including isolated points |
| `Query::sign(x)` | Positive, zero and negative sets of a scalar, with its domain |
| `Query::derivative(f,d)` | Same domain and exact values for the derivative of `f` and the expression `d` |
| `Goal::Strict` | Same domain and values, including undefinedness of predicates |
| `Goal::Common` | Same values on a nonempty overlap, with both domains reported |
| `Goal::Solutions` | Equal sets of true points of two predicates |
| `Goal::Implies` | Every solution on the left satisfies the right |

`Query::compare` takes a binary goal and both operands. `check_equivalence`
is shorthand for `Strict`. For predicates, `lost` and `extra` are the two
directed differences of their solution sets. An extra solution on the
right does not disprove a forward implication.

## Inspecting evidence

`Checked::statement` shows the parsed claim, including the target and
assumptions. `Checked::conclusion` reports the outcome and exact sets
restricted to those assumptions. `complete` describes the checked
partition. It can be true even when the claim is false. Inconsistent
assumptions and empty common domains give `Unknown` with a reason.
An error during parsing, search or replay produces no `Checked` value.

A solution boundary that is rational is shown as a reduced number,
including when found inside a higher-degree polynomial. For example
`3x^3-7x^2-6x+14=0` gives `\{-\sqrt{2},\sqrt{2},\frac{7}{3}\}`.
The output notation `\operatorname{Root}(P,(a,b))` denotes the unique
real root of `P` in the open interval `(a,b)`. It is a display form for
algebraic numbers. Use `Checked::certificate` for the ordered rational
points, isolators, cell states and exact counterexample location.
For storage use `Checked::export`. To [replay](CERTIFICATES.md) untrusted
evidence supply the expected LaTeX question independently to
`Session::verify_certificate`. The decoder rejects unknown fields,
duplicate keys and noncanonical coefficients.

## Rectangular affine systems

Use `solve_linear` for a real system with an explicit order of unknowns.
An input may be an equality, multiple equations in `cases`, or a rectangular
augmented matrix. The final matrix column is always the right-hand side.
The variable list selects the coordinates, even if a coefficient is zero.

```rust
use rustmath::{Session, Rational};
let session = Session::default();
let b = &mut session.budget();
let input = r"\begin{cases}2x+y=3\\4x+2y=6\end{cases}";
let vars = ["x", "y"];
let answer = session.solve_linear(input, &vars, b)?;
let point = answer.point_at(&[Rational::from(1)], b)?;
assert_eq!(point, Some(vec![Rational::one(), Rational::one()]));
let wire = answer.export(b)?;
let checked = session.verify_linear_certificate(input, &vars, &wire, b)?;
assert_eq!(answer, checked);
# Ok::<(), rustmath::Error>(())
```

`CheckedLinear::conclusion` contains a LaTeX description of the complete
set and a structured `LinearSpace`. For an affine space each direction
belongs to the free coordinate at the corresponding zero-based index
in `free_indices`. Any tuple of real parameter values is allowed.
`point_at` computes particular points at exact rational values. For a
unique point use `point_at(&[], b)`. An empty set returns `None`.

All operands must be affine at every step. Division requires a nonzero
constant. A matrix entry cannot contain variables. Use a context without
premises or a separate single-variable target. As with other questions,
review the expanded statement before replaying a definition. Evidence
binds the [actual program and variable order](CERTIFICATES.md#version-2-affine-spaces).
Choose the batch profile for large systems. Each certificate has a 1 MiB
wire limit. A computation which fits in memory can still exceed the
serialization or replay budget.

## Exact matrix operations

Use `matrix_product`, `matrix_inverse` and `matrix_nullspace` for closed
rational matrices in `\begin{pmatrix}...\end{pmatrix}` form. Replay checks
exact residuals (`A B = C` or `A X = I`), a nonzero kernel vector (`A v = 0`)
for singular square matrices, or a pivot minor plus complete kernel basis for
rectangular nullspaces.

```rust
use rustmath::{MatrixResult, MatrixTask, Rational, Session};

let s = Session::default();
let b = &mut s.budget();
let a = r"\begin{pmatrix}2&1\\1&-1\end{pmatrix}";
let inv = s.matrix_inverse(a, b)?;
let MatrixResult::Inverse { latex, .. } = &inv.conclusion().result else {
    return Err(rustmath::Error::Invariant("expected inverse"));
};
let prod = s.matrix_product(a, latex, b)?;
assert_eq!(
    prod.matrix_values(b)?,
    Some(vec![vec![Rational::one(), Rational::zero()], vec![Rational::zero(), Rational::one()]])
);
let wire = inv.export(b)?;
assert_eq!(s.verify_matrix_certificate(MatrixTask::Inverse, a, None, &wire, b)?, inv);
# Ok::<(), rustmath::Error>(())
```

## Projected questions

Use `Session::on_section` with a separate system and the ordered variable
names. One question can compare expressions, find solutions or signs, or
bound a rational function. All its premises have their original meaning.
For example, `xy` on the unit segment has a maximum at the midpoint.
Deleting that point leaves a supremum of `1/4` and no maximizer.

```rust
use rustmath::{SectionQuery, Session, Status};

let mut b = rustmath::Budget::default();
let s = Session::default().assuming(r"x\ge0", &mut b)?
    .assuming(r"y\ge0", &mut b)?.assuming(r"x\ne y", &mut b)?;
let vars = &["x", "y"];
let q = SectionQuery::Bounds("xy");
let r = s.on_section(q, "x+y=1", vars, &mut b)?;
assert_eq!(r.conclusion().status(), Status::Certified);
assert_eq!(r.conclusion().single()?.coordinate, "y");
assert_eq!(r.finite_minimizers(&mut b)?.map(|v| v.len()), Some(2));
assert_eq!(r.finite_maximizers(&mut b)?.map(|v| v.len()), Some(0));
let wire = r.export(&mut b)?;
let verified = s.verify_section_certificate(q, "x+y=1", vars, &wire, &mut b)?;
assert_eq!(r, verified);
# Ok::<(), rustmath::Error>(())
```

Pass `Query::solve("xy=0")` instead of `SectionQuery::Bounds("xy")`
for the zeros. Read `conclusion().charts()` to get each coordinate and
its sets. Use `conclusion().single()?` when you expect one chart.
`finite_solutions`, `finite_minimizers`, `finite_maximizers` and
`counterexample_point` return full exact vectors in the supplied order.
For finite-set methods `None` denotes infinitely many points. A finite
set is in chart order, then increasing local coordinate. `lift` requires
one chart. `lift_on(index, &t, &mut b)` recovers the original point on
a particular chart before the extra premises and question. It returns
`None` for a value outside that chart's projection domain.

The same call supports a rational graph. In this example `z` simplifies
to `y+1` wherever it is defined. The original constraint removes two
points where the simplified expression would have given `z=2`.

```rust
use rustmath::{Budget, Query, Session, Status};

let mut b = Budget::default();
let s = Session::default();
let system = r"\begin{cases}y=x^2\\z=(y^2-1)/(y-1)\end{cases}";
let vars = &["x", "y", "z"];
let r = s.on_section(Query::solve("z=2"), system, vars, &mut b)?;
assert_eq!(r.conclusion().status(), Status::Certified);
assert_eq!(r.conclusion().single()?.coordinate, "x");
assert_eq!(r.finite_solutions(&mut b)?.map(|v| v.len()), Some(0));
let q = Query::solve("z=3");
let r = s.on_section(q, system, vars, &mut b)?;
assert_eq!(r.finite_solutions(&mut b)?.map(|v| v.len()), Some(2));
let proof = r.export(&mut b)?;
assert_eq!(s.verify_section_certificate(q, system, vars, &proof, &mut b)?, r);
# Ok::<(), rustmath::Error>(())
```

Read `projection_domain` for the system on its own. `admissible_domain`
also applies the premises. The expression can introduce further holes.
In particular, an exact witness to a domain mismatch must survive lifting
even when one side of a comparison has no value there.

The planner first tries an affine system, then direct rational assignments
in any row order. For an implicit graph it can also solve groups of rows
linear in the next coordinate or a final block jointly linear in all
remaining coordinates. Coefficients may depend rationally on already
bound coordinates. It tries the caller's coordinate order under
one budget. A free fiber obstructing one orientation can allow another.

In a simultaneous block, even a removable singularity in the generic
solution may conceal additional points. Here the ordinary solution
`x=y=1/(t+1)` gives `(0,1,1)` for `x=1`. At `t=1` a whole line
survives and gives `(1,1,0)`. The system has no point at `t=−1`.

```rust
use rustmath::{Budget, Query, Session};

let mut b = Budget::default();
let sys = r"\begin{cases}t x+y=1\\x+t y=1\end{cases}";
let q = Query::solve("x=1");
let r = Session::default().on_section(q, sys, &["t", "x", "y"], &mut b)?;
assert_eq!(r.conclusion().charts().len(), 2);
assert_eq!(r.finite_solutions(&mut b)?.map(|v| v.len()), Some(2));
# Ok::<(), rustmath::Error>(())
```

For example, `s.on_section(Query::solve("x=2y"), "xy=1", &["x","y"], &mut b)`
uses `y=1/x` and excludes zero. The two solutions lift to
`(√2,√2/2)` and `(-√2,-√2/2)`. For `xy=x` alone, division would lose the
line `x=0`. Here the answer has two disjoint charts. The first uses `x`
with `y=1` and `x≠0`. The second uses `y` with `x=0`, including the
intersection. Extra premises such as `x>0` restrict the question after
both charts have been constructed.

```rust
use rustmath::{Budget, Query, Rational, SectionConclusion, Session};

let mut b = Budget::default();
let q = Query::solve("x+y=1");
let r = Session::default().on_section(q, "xy=x", &["x","y"], &mut b)?;
assert!(matches!(r.conclusion(), SectionConclusion::Union(_)));
let t = Rational::zero().into();
assert!(r.lift_on(0, &t, &mut b)?.is_none());
assert!(r.lift_on(1, &t, &mut b)?.is_some());
assert_eq!(r.finite_solutions(&mut b)?.map(|v| v.len()), Some(1));
# Ok::<(), rustmath::Error>(())
```

`SectionUnion` exposes the overall status and, when present, the
counterexample with its chart index or the global bounds. A finite
`SectionBound` lists all tied `charts` and the subset `attaining_charts`.
For example, the infimum of `x²+y²` on the same system under `y≥1` is
one on both charts. Only the second contains a minimizer, `(0,1)`.

For a row polynomial in one new coordinate the planner can also try
a [complete graph product](ALGEBRA.md#products-in-two-orientations).
The same projection works for expanded equations. The following system
gives three lines. At `x=0` the entire vertical line is required, so
dividing away a power of `x` would lose a solution.

```rust
use rustmath::{Budget, Query, Session};
let mut b = Budget::default();
let r = Session::default().on_section(Query::solve("y=1"),
    "x y^2=x^3", &["x","y"], &mut b)?;
assert_eq!(r.conclusion().charts().len(), 3);
assert_eq!(r.finite_solutions(&mut b)?.map(|v| v.len()), Some(3));
# Ok::<(), rustmath::Error>(())
```

Multiple factors can meet at a point. Only the earliest eligible
graph owns that point. A zero denominator on another graph has no
effect there. Products and free fibers can nest. Unresolved factors
prevent a complete answer along that orientation.

Graphs can run in opposite directions. Here `y=x²` uses `x` as its
coordinate, and `x=y²` uses `y`. The two crossings appear once each.

```rust
use rustmath::{Budget, Query, Session};
let mut b = Budget::default();
let r = Session::default().on_section(Query::solve("x=y"),
    "(y-x^2)(x-y^2)=0", &["x","y"], &mut b)?;
let charts = r.conclusion().charts();
assert_eq!(charts.len(), 2);
assert_eq!(charts[0].coordinate, "x");
assert_eq!(charts[1].coordinate, "y");
assert_eq!(r.finite_solutions(&mut b)?.map(|v| v.len()), Some(2));
# Ok::<(), rustmath::Error>(())
```

All residual equations, competing definitions and unused coordinates
restrict the graph. `SectionSpace::Graph` lists definitions in evaluation
order. Direct assignments retain their original expression. Implicit
bindings display a reduced quotient in the selected coordinate. Use
the projection domain alongside these definitions.

[Replay](CERTIFICATES.md#version-3-sections) accepts at most one
free coordinate per chart. An affine point or contradiction uses the first column as
projection. An inconsistent system certifies empty solution and value
sets. A comparison on that system, or mutually inconsistent additional
premises, gives `Unknown`. A function undefined everywhere on a feasible
set has an empty domain. For an expanded program, pass the mathematical
inputs returned by `statement()` and its premises to replay.

### Finite intersections in the plane

For systems of two variables with finitely many complex solutions,
the planner can use a [separating linear form](ALGEBRA.md#separating-linear-coordinates).
A single chart then has `SectionSpace::Plane`, an equation such as
`t=x+2y` and two ordered definitions in terms of `t`. The chart chooses
a fresh name if the system already uses `t`. Read sets on that axis.
`finite_solutions` and the bound winners use the original coordinates.

```rust
use rustmath::{Budget, Query, SectionSpace, Session};
let mut b = Budget::default();
let system = r"\begin{cases}x^2+y^2=2\\x^2+2y^2=3\end{cases}";
let r = Session::default().on_section(Query::solve("xy>0"), system,
    &["x","y"], &mut b)?;
let chart = r.conclusion().single()?;
assert!(matches!(chart.space, SectionSpace::Plane { .. }));
assert_eq!(r.finite_solutions(&mut b)?.map(|p| p.len()), Some(2));
# Ok::<(), rustmath::Error>(())
```

The system has all four combinations of `±1`. The query keeps the
two points with equal signs. A predicate such as `x=x` selects the
entire real intersection. Additional assumptions may still exclude
points. The input equations for this route must be polynomials with
rational coefficients. The query can have its own denominators.

## Exact real solutions

`Checked::finite_solutions` requires a certified solve result. It returns
`Some(values)` in increasing order for a finite set, including an empty
vector when there is no solution. `None` denotes an infinite set. A
failed computation or inconsistent premises give an error. Use
`Checked::solution_points` for reusable LaTeX descriptors of the same
finite set without another root search.

```rust
use rustmath::{AtPoint, Error, Order, Query, Session};
let s = Session::default();
let b = &mut s.budget();
let values = s.solve("x^3=2", b)?.finite_solutions(b)?
    .ok_or(Error::Invalid("expected a finite set"))?;
let point = &values[0];
let test = s.run(Query::sign("x^6-4"), b)?;
assert!(matches!(test.at(point, b)?, AtPoint::Admitted { order: Order::Zero, .. }));
# Ok::<(), rustmath::Error>(())
```

An `ExactReal` is either a `Rational` or an irrational root of a
square-free polynomial in `t` with strict isolating bounds. Use
`as_rational`, `defining_polynomial`, `isolator`, and `sign` to inspect
it. `try_cmp` tests mathematical order even across unrelated proofs and
distinct defining polynomials. `enclose(bits, budget)` returns a
closed rational interval of width at most `2^-bits`.

Exact field arithmetic (`add`, `sub`, `mul`, `div`, `neg`, `abs`,
`inv`), integer powers (`pow`), and real roots (`sqrt`, `nth_root`)
combine exact real values directly and collapse rational cancellations
back to `Rational`:

```rust
use rustmath::{AtPoint, ExactReal, Order, Query, Rational, Session};
let s = Session::default();
let b = &mut s.budget();
let a = ExactReal::from(Rational::from(2)).sqrt(b)?;
let c = ExactReal::from(Rational::from(3)).sqrt(b)?;
let sum = a.add(&c, b)?;
let diff = c.sub(&a, b)?;
assert_eq!(sum.mul(&diff, b)?.as_rational(), Some(&Rational::one()));
let check = s.run(Query::sign("x^4-10x^2+1"), b)?;
assert!(matches!(check.at(&sum, b)?, AtPoint::Admitted { order: Order::Zero, .. }));
# Ok::<(), rustmath::Error>(())
```

`Checked::at` locates a value in the replayed partition. A point outside
the premises gives `OutsideAssumptions`. Inside the premises, a hole in
the domain still gives `State::Undefined`. The certificate establishes
the cells. [Point lookup](CERTIFICATES.md#comparing-exact-real-values)
and refinement are separate computations, charged to the caller's budget.

### Rational powers

Use a constant rational exponent or an indexed root in a comparison.
Negative bases work for reduced odd denominators. Each intermediate
operation retains its domain, including holes from cancellation.

```rust
use rustmath::{Query, Session, Status};
let s = Session::default();
let b = &mut s.budget();
let expr = r"\sqrt[3]{x} < \sqrt[5]{x}";
let c = s.solve(expr, b)?;
assert_eq!(c.conclusion().solutions.as_deref(),
           Some(r"(-\infty,-1) \cup (0,1)"));
let wire = c.export(b)?;
assert_eq!(s.verify_certificate(Query::solve(expr), &wire, b)?, c);

let p = s.solve("x^{-2/3}=1", b)?;
assert_eq!(p.conclusion().domain, r"(-\infty,0) \cup (0,\infty)");
assert_eq!(p.conclusion().solutions.as_deref(), Some(r"\{-1,1\}"));
let same = s.check_equivalence("(x^{2/3})^{3/2}", "|x|", b)?;
assert_eq!(same.conclusion().status, Status::Certified);
# Ok::<(),rustmath::Error>(())
```

The same operations work on a parameter after a section substitution.

### Arithmetic with square roots

Sums, differences, products and quotients can include nested square
roots, absolute values and powers with a power of two in the reduced
denominator. All operations keep their original domains. Negative
exponents and division exclude zeros on the selected real branch.
A combined expression can use up to six distinct
[quadratic generators](CERTIFICATES.md#arithmetic-with-square-roots)
within the arithmetic budget.

```rust
use rustmath::{Query, Session};
let s = Session::default();
let b = &mut s.budget();
let expr = r"\sqrt{x}+\sqrt{x+3}<\sqrt{2x+7}";
let c = s.solve(expr, b)?;
assert_eq!(c.conclusion().domain, r"[0,\infty)");
assert_eq!(c.conclusion().solutions.as_deref(), Some("[0,1)"));
let wire = c.export(b)?;
assert_eq!(s.verify_certificate(Query::solve(expr), &wire, b)?, c);

let p = s.solve(r"\frac{x-1}{\sqrt{x}-1}=\sqrt{x}+1", b)?;
assert_eq!(p.conclusion().solutions.as_deref(),
           Some(r"[0,1) \cup (1,\infty)"));
# Ok::<(),rustmath::Error>(())
```

Sums of unrelated cube roots generally exceed this fragment. The
source of a derivative or a global bound must reduce to a rational
function on a supported domain.

### Logarithmic comparisons

Use `\log_{b}(u)` for an explicit base and `\ln(u)` for a natural
logarithm. The arguments and bases can depend on the real coordinate.
Products, quotients and rational multiples are supported when
[signs and cancellation](CERTIFICATES.md#order-of-real-logarithms)
reduce the comparison to algebraic order. This includes a change of
base, proportional constant bases and variable bases crossing 1.
[Power relations](CERTIFICATES.md#relations-between-powers) can also
reduce `\log_{x^3}(x^5)` to `5/3` while preserving both `x > 0`
and `x ≠ 1`.

```rust
use rustmath::{Session, Status};
let s = Session::default();
let b = &mut s.budget();
let c = s.solve(r"\log_x(2)>\log_x(3)", b)?;
assert_eq!(c.conclusion().domain, r"(0,1) \cup (1,\infty)");
assert_eq!(c.conclusion().solutions.as_deref(), Some("(0,1)"));
let e = s.check_equivalence(r"\frac{\ln(x)}{\ln(x)}", "1", b)?;
assert_eq!(e.conclusion().status, Status::Disproved);
# Ok::<(), rustmath::Error>(())
```

An independent real cover needs algebraic boundaries. A nonzero
rational level of `\ln(x)` alone is outside this fragment.

## Exact values by substitution

`Session::evaluate_at` takes a rational function and an argument supplied
as LaTeX or as a borrowed `ExactReal`. The latter can come directly from
`finite_solutions` or from a previous `CheckedValue::value`. Replay
confirms the result at that argument independently of the search.

```rust
use rustmath::{Error, PointResult, Session};
let s = Session::default();
let b = &mut s.budget();
let v = s.evaluate_at("1/(x-3)", r"\sqrt{2}", b)?;
let q = v.statement();
let wire = v.export(b)?;
let checked = s.verify_value_certificate(&q.left, q.at.as_str(), &wire, b)?;
let y = checked.value(b)?.ok_or(Error::Invalid("expected a value"))?;
let inverse = s.evaluate_at("1/x+3", &y, b)?;
assert!(matches!(inverse.conclusion().result, PointResult::Value { .. }));
# Ok::<(), rustmath::Error>(())
```

An argument may be a rational expression with no symbols, a signed square
root of a nonnegative rational, or `\operatorname{Root}(P,(a,b))`.
Here `P` is a nonconstant square-free polynomial in the local symbol `t`.
The endpoints are rational, neither is a root and exactly one root lies
strictly between them. The argument never executes session definitions.
`ExactReal::latex` and the `exact` field of `PointResult::Value` return
a descriptor that can be used again. The `value` field is for display.

The statement fixes the expanded function, target, premises, interpretation
and canonical argument. The checker binds the full defining polynomial
and isolator, so a mathematically equivalent description with a different
isolator can require a new certificate. `OutsideAssumptions` takes priority
if any premise is false or undefined. `Undefined` then accounts for all
holes and poles, including canceled denominators. Only `Value` supplies
an exact number. All three are independently checked outcomes. See the
[point evaluation contract](CERTIFICATES.md#version-3-point-evaluation).

## Rational function analysis

`Session::analyze` studies a univariate rational expression over the
reals. It preserves all exclusions in the original input. For the
larger sign fragment, including rational powers and absolute values,
use `Session::run(Query::sign(...), budget)`.

```rust
use rustmath::{Infinity, Session};
let s = Session::default();
let b = &mut s.budget();
let v = s.analyze("x+1/x", b)?;
let a = v.conclusion();
assert_eq!(a.intrinsic_poles, r"\{0\}");
assert_eq!(a.strict_local_minima, r"\{1\}");
assert_eq!(a.vertical_asymptotes[0].left, Some(Infinity::Negative));
let json = v.export(b)?;
let same = s.verify_analysis_certificate(&v.statement().left, &json, b)?;
assert_eq!(same, v);
# Ok::<(), rustmath::Error>(())
```

The [independent certificate](CERTIFICATES.md#version-3-rational-function-analysis)
covers the joint sign table and reduced extension. The library uses the
first derivative test to present their consequences. Read `proof_scope`
when displaying or reusing this result.

- `intrinsic_domain`, `intrinsic_holes` and `intrinsic_poles` describe the
  original expression before restrictions. An everywhere undefined input
  has no extension and no isolated holes or poles.
- `domain`, `signs` and `derivative_signs` restrict the table to the
  caller's premises. `derivative_signs.zero` gives the admitted stationary
  points of the original function, including entire constant pieces.
- `variation` gives maximal nontrivial intervals of strict increase,
  strict decrease or constancy. Included turning points belong to both
  adjacent pieces. Removing a point always separates intervals.
- Strict local extrema are relative to the admitted domain. An included
  endpoint can be a one-sided extremum. By convention isolated points
  appear separately and are omitted from both strict extrema sets.
- A vertical asymptote needs a pole and at least one adjacent interval in
  the admitted domain. A missing side has no admissible approach.
  `end_behavior` describes only unbounded tails of that domain. On each
  reported tail the difference from `polynomial` tends to zero. A constant
  gives a horizontal line and a degree-one polynomial an oblique line.
  `exact` records agreement everywhere on the original domain.

An inconsistent premise set gives `Unknown`. A consistent premise set may
still leave an empty function domain. This is a checked empty domain.

## Global bounds

`Session::bounds` computes the exact infimum and supremum of a rational
function over the domain left by the caller's assumptions and all
original exclusions. A finite bound can be sharp even if the function
never takes that value. `optimizers` contains every argument of attainment.

```rust
use rustmath::{Bound, Bounds, Session};
let s = Session::default();
let b = &mut s.budget();
let s = s.assuming("x>0", b)?.assuming(r"x\ne 1", b)?;
let v = s.bounds("x+1/x", b)?;
if let Bounds::Nonempty {
    infimum: Bound::Finite { value, attained, optimizers, .. },
    supremum: Bound::Unbounded,
} = &v.conclusion().result {
    assert_eq!(value, "2");
    assert!(!attained);
    assert_eq!(optimizers, r"\varnothing");
}
let wire = v.export(b)?;
let same = s.verify_bounds_certificate(&v.statement().left, &wire, b)?;
assert_eq!(same, v);
# Ok::<(), rustmath::Error>(())
```

`Bounds::Empty` has no bounds. Check `status` before using it. Inconsistent
assumptions give `Unknown`. For a finite bound `infimum(b)?` or
`supremum(b)?` returns a reusable `Some(ExactReal)` regardless of attainment.
Both an infinite bound and an empty domain return `None`. The
[checker](CERTIFICATES.md#version-3-global-bounds) derives every attaining
cell from the original question, so no search for images is needed
during external replay.

## Rational enclosures

`Enclosure::new(lo, hi)` and `Enclosure::from_ball(center, radius, budget)`
construct closed rational boxes, including singletons. The closed interval
supports negation, `abs`, `hull`, `intersection`, `subset_of`, outward dyadic
rounding (`round_outward`), addition, subtraction, multiplication, division
and integer powers. Division fails when its divisor contains zero. A
nonpositive power requires a base interval disjoint from zero. `sign()`
returns `None` when more than one sign is possible. Only `[0,0]` proves a
zero this way.

`sqrt(bits, budget)` and `nth_root(degree, bits, budget)` preserve exact
rational roots and round remaining endpoints outward to multiples of
`2^(-bits)` with error below one grid step. Even degrees require a nonnegative
interval, while odd degrees accept negative and zero-straddling intervals.

```rust
use rustmath::{Budget, Enclosure, Rational};

let mut b = Budget::default();
let ball = Enclosure::from_ball(Rational::from(-8), Rational::zero(), &mut b)?;
assert_eq!(ball.nth_root(3, 8, &mut b)?, Enclosure::point(Rational::from(-2)));
let root = Enclosure::point(Rational::from(2)).nth_root(3, 16, &mut b)?;
assert!(root.lower().pow(3, &mut b)? <= Rational::from(2));
assert!(root.upper().pow(3, &mut b)? >= Rational::from(2));
# Ok::<(), rustmath::Error>(())
```

In `math_algebra`, `Poly::range_centered` tightens interval Horner evaluation
via the mean-value form, and `Poly::newton_step` / `Poly::newton_refine`
return a `NewtonOutcome` certifying uniqueness (`UniqueRoot`) or nonexistence
(`NoRoot`) whenever the stated regularity precondition `0 ∉ P'(X)` holds.
These operations carry numerical inclusion bounds. They do not issue
a standalone certificate for an arbitrary mathematical claim.

## Simplifying without losing exclusions

`Session::simplify` proposes a normalized rational expression with explicit
nonzero guards. `Session::check_rewrite` accepts an independently supplied
candidate and guards. Both check that the original domain equals the full
guarded domain before assuming any new condition. Strict equality under
the guards then checks the values. Both proofs are separately available.

For `\frac{x}{x}` the value is `1` with guard `x \ne 0`. Omitting that
guard fails. Adding `x>0` would discard negative inputs and fails as well.
An empty original domain can be certified. Then `RewriteCheck::value`
returns `None` and no placeholder constant is presented as a result.

## Checking a reason

`Session::verify_step(query, reason, budget)` returns a checked statement
and a separate assessment of the proposed rule. An omitted reason is
`NotClaimed`. Check `accepted()` before using a transition. A true
statement can come with an invalid explanation. For example, `x=0` and
`x^2=0` have the same solutions. Claiming an invertible multiplication by
`x` fails the nonzero condition at zero.

- `Identity` checks the original graph. `Swap` exchanges the operands and
  reverses an order relation. `SignTable` uses direct replay.
- `Simplify` checks both corresponding operands with strict equality under
  the session assumptions. Each operand retains its own domain. Equal
  solution sets alone cannot justify collecting like terms.
- `Add`, `Multiply` and `Divide` check the operand on the source domain,
  including its sign for inequalities. The expected operation on each
  side must agree with the corresponding submitted side on that domain.
- `Square` can generate candidates in the forward direction. For a
  reversible equality the rule requires a common sign. For inequalities
  it checks the direction on nonnegative or nonpositive sides.
- `RemoveSqrt` expects `u=v^2\land v\ge 0` for `\sqrt{u}=v`.
  `RemoveAbs` expects `(u=v\lor u=-v)\land v\ge 0` for `|u|=v`.
  These two rules check the exact shape of the intermediate expression.

Each obligation has its own checked statement. Failure of a sufficient
condition for a rule leaves the independent assessment of the proposition
intact. `needs_reverse_check()` reports extra candidates after a valid
implication.

## Differentiation

`Session::differentiate` computes the derivative of a univariate rational
expression over the reals. `Session::check_derivative` checks a supplied
candidate and optional guards. Both return a `RewriteCheck` with the domain,
all required guards and separate checks for domain and value. To verify a
claim without guards use `Session::run(Query::derivative(f,d), budget)`.

For `\frac{x^3}{x}` the result is `2 \cdot x` subject to `x\ne0`. Dropping
the guard would extend the domain. The checker differentiates the original
expression before restricting comparisons by assumptions, even when the
context admits only a single point. An empty source domain cannot produce
a certified derivative. The candidate must be defined precisely on the
original domain after applying any proposed guards.

## Checking a derivation

`Session::verify_chain` checks a `Chain` with a start, nonempty list of
`Link` values, optional answer and optional overall goal. Node zero is
the start. Links are numbered from one and refer to an earlier node
through `from`. Each edit causes a full recheck. The default goal is
strict equality for scalars and equal solution sets for predicates.

- A `Step` transforms the indicated node. It can supply a reason, a
  direction and a `when` guard. Siblings require explicit guards.
  The checker proves coverage of the parent solutions, including points
  where a guard is undefined. Cases may overlap.
- An `Exclude` proves that no parent solution satisfies its guard.
  It cannot have descendants.
- A `Filter` after an implication must retain a subset of the candidates
  and prove equality with the original solution set in that branch.

A terminal predicate includes every guard on its path. The guarded union
is compared with any explicit answer. The checker separately compares
the original question with the final answer. Inspect `ChainCheck::issue`
and `accepted` before relying on the derivation. A failed link blocks its
descendants. Its siblings can still provide diagnostics. A missing case
or an unfiltered extra root blocks a complete proof.

## Checking derivations on a section

`Session::restrict` binds a snapshot of the session, a system and its
ordered coordinates. A `Section` supports `verify_step` and `verify_chain`.
The caller can inspect `StepCheck<CheckedSection>` and
`ChainCheck<CheckedSection>` in the same way as ordinary derivations.
Each obligation includes the system and all premises in its scope. Use
`counterexample_point` on a failed check for a vector in the supplied
coordinate order.

```rust
use rustmath::{Budget, Chain, ChainIssue, Goal, Link, Query, Reason, Session};

let b = &mut Budget::default();
let s = Session::default().restrict("xy=0", &["x", "y"], b)?;
let q = Query::compare(Goal::Solutions, "xy=0", "y=0");
let rule = Reason::Divide { divisor: "x".into() };
let step = s.verify_step(q, Some(&rule), b)?;
assert!(!step.accepted());
assert!(step.statement().counterexample_point(b)?.is_some());

let branch = |when: &str, to: &str| Link::Step {
    from: 0, to: to.into(), goal: None, when: Some(when.into()), reason: None,
};
let mut chain = Chain {
    start: "xy=0".into(), steps: vec![branch(r"x\ne0", "y=0")],
    answer: Some(r"x=0\lor y=0".into()), goal: None,
};
let first = s.verify_chain(&chain, b)?;
assert_eq!(first.issue(), Some(ChainIssue::MissingCase { parent: 0 }));
chain.steps.push(branch("x=0", "x=0"));
assert!(s.verify_chain(&chain, b)?.accepted());
# Ok::<(), rustmath::Error>(())
```

An explicit case with inconsistent premises cannot justify a positive
step. Use `Exclude` to prove that the case contributes no solutions.
All coordinates, including those in blocked descendants, must occur in
the coordinate list.

## Replaying a whole derivation

`StepCheck`, `ChainCheck` and `RewriteCheck` expose the expanded LaTeX
`submission()` and
`export(budget)`. Keep the question, interpretation, coordinate names,
system and premises independently of the proof. A successful replay can
reproduce a **rejection**. Inspect `accepted()` and the individual checks.

```rust
use rustmath::{DerivationCheck, Goal, Query, Reason, ReasonStatus, Session};

let s = Session::default();
let b = &mut s.budget();
let q = Query::compare(Goal::Solutions, "x^2=0", "x=0");
let step = s.verify_step(q, Some(&Reason::Divide { divisor: "x".into() }), b)?;
let expected = step.submission().clone();
let proof = step.export(b)?;

let reader = Session::default();
let copy = reader.verify_derivation_certificate(&expected, &proof, &mut reader.budget())?;
assert!(!copy.accepted());
assert!(matches!(copy, DerivationCheck::Step(s)
    if s.reason() == ReasonStatus::UnmetCondition));
# Ok::<(), rustmath::Error>(())
```

Use `Session::assuming_claim` for expanded premises. On a section use
`Session::restrict_claim` with the expanded system and ordered variables,
then `Section::verify_derivation_certificate`. The decoder compares the
entire submitted graph, including the argument to each rule. Preserve
its exact expanded spelling. Local definitions and functions are never
invoked during replay. A corrected step or chain has its own submission
and its own export. A `Rewrite` submission retains both operands, the
goal and all domain guards, even when the proposed replacement failed.
For a rewrite `accepted()` requires a usable value. The empty partial
function has no such value even when its domain comparison succeeded.

```rust
use rustmath::{DerivationCheck, Session};

let s = Session::default();
let b = &mut s.budget();
let proposed = s.differentiate("1/(1/x)", b)?;
let proof = proposed.export(b)?;
let result = s.verify_derivation_certificate(proposed.submission(), &proof, b)?;
assert!(result.accepted());
assert!(matches!(result, DerivationCheck::Rewrite(r)
    if r.value() == Some("1") && !r.guards().is_empty()));
# Ok::<(), rustmath::Error>(())
```

See the [proof boundary](CERTIFICATES.md#whole-derivation-replay).

## Resources and snapshots

Clone `Session` to fork it. `assuming` and `for_variable` return new
values. Save a snapshot by retaining the previous value. The default
interpretation is school mathematics. `Session::new` selects a mode and
budget profile. Without an explicit target, a single free name is
inferred across all inputs and premises. Constant questions default to `x`.

Use a fresh `session.budget()` per request or share one budget across a
larger operation. Retain `budget.cancellation()` to interrupt work from
another thread. `budget.usage()` exposes the counters. Large proofs need
enough input and output capacity for the complete envelope. The independent
checker also enforces its own [limits](CERTIFICATES.md).


## Diagnose a submission and request a correction

`Session::review_step` and `Session::review_chain` take a `ReviewMode`
alongside the original question and the shared budget. `Validate` keeps
the direct verdict. `Diagnose` classifies the first issue and includes an
exact witness when available. `Repair` can also return an independently
checked proposal. Always inspect `original` for the submitted verdict.

- A true statement with an invalid explanation may be justified by direct
  replay, marked `ReplaceReason`. The original justification still fails.
- Missing or extra isolated solutions can be restored or excluded using
  the certified boundary points. A nonrational boundary uses its defining
  polynomial and isolation interval. A missing sign condition in removal
  of a principal square root or absolute value has its own check.
- When a scalar rewrite extends the domain, `StepRepair::Guarded` retains
  the candidate and explicitly proves the domain of the restricted result.
  The guards are part of the output. They cannot change the premises.
- A graph edit can replace one link, add a missing finite case or assemble
  a corrected answer from proven leaves. All nodes, coverage, dependencies
  and the endpoint must pass a fresh check for the proposal to be returned.

The search is intentionally incomplete. An interval of missing solutions
cannot be replaced by a single sample. A change that would need a second
repair downstream is withheld. A resource failure still ends the call.

`Section::review_step` and `Section::review_chain` support the same
modes. On a section, a `ReviewWitness` carries a chart index and an exact
vector alongside the sample in that chart. Point repairs fix every
coordinate at once. For example, on `xy=0` the two points satisfying
`x+y=1` are `(1,0)` and `(0,1)`. Combining separate lists of possible
coordinates would incorrectly accept `(0,0)`.

```rust
use rustmath::{Budget, Goal, Query, ReviewMode, Session, StepRepair};

let b = &mut Budget::default();
let s = Session::default().restrict("xy=0", &["x", "y"], b)?;
let q = Query::compare(Goal::Solutions, "x+y=1", "x=1");
let review = s.review_step(q, None, ReviewMode::Repair, b)?;
assert!(!review.original.accepted());
let witness = review.diagnosis.and_then(|d| d.witness);
assert_eq!(witness.map(|w| w.coordinates), Some(vec!["0".into(), "1".into()]));
if let Some(StepRepair::Replacement { right, reason, check, .. }) = review.repair {
    assert!(check.accepted());
    let corrected = Query::compare(q.goal, q.left, &right);
    assert!(s.verify_step(corrected, Some(&reason), b)?.accepted());
} else {
    return Err(rustmath::Error::Invariant("expected a point repair"));
}
# Ok::<(), rustmath::Error>(())
```

For scalar rewrites `Section::check_rewrite` first proves equality of
the source domain and the guarded target domain on the given system.
Only then can the value check assume the guards. Inspect
`domain_check().conclusion().charts()` for the separate domains.

## Parametric decomposition and quantifiers

`Session::decompose_parameter` partitions the real line of one free `parameter`
into open intervals and critical points (including irrational algebraic cuts)
for a rational predicate in `(parameter, variable)`, classifies structural
degeneracies on each critical fiber, and projects `Quantifier::Cells`,
`Quantifier::Exists`, `Quantifier::Forall` or `Quantifier::ExistsUnique`.

```rust
use rustmath::{Degeneracy, ParametricDecision, Quantifier, Session, Status};

let s = Session::default();
let b = &mut s.budget();
let expr = r"x^2 + a x + \frac{1}{2} = 0";
let r = s.decompose_parameter(expr, "a", "x", Quantifier::ExistsUnique, b)?;
assert_eq!(r.conclusion().status, Status::Certified);
assert_eq!(r.conclusion().decision, ParametricDecision::Conditional);
assert_eq!(r.conclusion().true_region, r"\{-\sqrt{2},\sqrt{2}\}");
assert!(r.conclusion().cells[1].degeneracies.contains(&Degeneracy::RootCollision));

let wire = r.export(b)?;
let checked = s.verify_parametric_certificate(
    expr, "a", "x", Quantifier::ExistsUnique, &wire, b,
)?;
assert_eq!(checked, r);
# Ok::<(), rustmath::Error>(())
```

Inspect `conclusion().cells` for each parameter cell's LaTeX `region`, interior
`sample`, `admitted` status, `quantified` truth value, `fiber` cell counts and
independently detected `degeneracies` (`LeadingCoefficientZero`,
`PolynomialVanished`, `DenominatorVanished`, `RootCollision`). Domain holes and
vanishing denominators are retained before cancellation; assumptions in `s` can
restrict either `parameter`, `variable` or both. See the
[parametric certificate contract](CERTIFICATES.md#version-1-parametric-real-algebraic-decomposition).

## Export a theorem

Call `checked.export_lean(&mut budget)?` after `run`, `verify_certificate`,
`solve_linear` or `verify_linear_certificate`. The resulting `LeanExport`
has `theorem`, `proposition`, `scope` and `source` fields. Ordered-field
exports cover rational operations and absolute values (`|x|`) with rational
endpoints; linear-system exports emit a quantified equivalence for affine
spaces or an impossibility theorem for empty systems. A refuted comparison
exports a counterexample. Check the returned file in Lean before attributing
any formal guarantee to it. The [coverage and proof boundaries](CERTIFICATES.md)
apply independently of the Rust verdict.

```rust
use rustmath::{LeanProposition, Session};

let s = Session::default();
let mut b = s.budget();
let abs_lean = s.solve("|x-1|=2", &mut b)?.export_lean(&mut b)?;
assert_eq!(abs_lean.proposition, LeanProposition::SolutionSet);
let lin_lean = s
    .solve_linear(r"\begin{cases}2x+y=5\\x-y=1\end{cases}", &["x", "y"], &mut b)?
    .export_lean(&mut b)?;
assert_eq!(lin_lean.proposition, LeanProposition::LinearSystem);
# Ok::<(), rustmath::Error>(())
```

## Program snapshots

```rust
use rustmath::{Interpretation, Profile, Session, Timing};
let s = Session::new(Interpretation::Programmable, Profile::Interactive);
let mut b = s.budget();
let s = s.define("a", "2", Timing::Captured, &mut b)?
    .define("f(t)", r"a\cdot t", Timing::Delayed, &mut b)?
    .define("g(x)", "f(x)+a", Timing::Captured, &mut b)?;
let fork = s.define("a", "3", Timing::Captured, &mut b)?;
assert_eq!(fork.simplify("f(5)", &mut b)?.value(), Some("15"));
assert_eq!(fork.simplify("g(5)", &mut b)?.value(), Some("12"));
# Ok::<(), rustmath::Error>(())
```

`Captured` freezes the reachable globals of the current snapshot.
`Delayed` resolves globals when invoked and supports bounded recursion.
Bodies are pure and are evaluated on demand. A caller's local variables
can enter a named function only through its arguments. The target variable
and names free in premises cannot be rebound. Definitions are scoped to
the returned session. Keep the parent to restore or fork.

`Session::evaluate` returns an `Evaluation` with a separate `expansion`
and `result`. Inspect the `Computation` variant to distinguish a checked
scalar rewrite, a predicate, sign information, a list or symbolic output.
Each element of a list can carry its own proof. Evaluating a strict list
requires every element to be defined.

`Session::parse` reads syntax. `Session::expand` returns the original and
expanded graphs and a trace of the names used. Function previews with
`contains_function` set cannot carry captured environments through text.
Use the binding in the original snapshot to apply the function.
[Language examples](LATEX.md) cover strict arguments and lazy branches.

Mathematical operations in programmable mode interpret user expressions
once. Definitions, branch choices and substitutions are outside the
trusted checker. A proof covers precisely the expanded `Statement`,
including its variable, mode and assumptions. For `verify_certificate`
supply that statement verbatim. Replay neither runs definitions nor trusts
a user rule. Supplying the initial program instead of its expanded claim
can therefore fail. A repair that would reinterpret a captured free name
under a different global binding is withheld.

## Structured equation extraction

`Session::affine_equation` and `Session::quadratic_equation` decompose a
single-variable total polynomial equality over `Q` into exact coefficients
and canonical step formatters. Expressions with denominators, excluded
points or higher degrees return `Ok(None)`. Purely affine equations belong
to `affine_equation`, while equalities with degree two on at least one side
belong to `quadratic_equation`. Extraction is a search step; callers must
still certify derived propositions independently.

```rust
use rustmath::{Goal, Query, Rational, Session, Status};

let s = Session::default();
let mut b = s.budget();
let eq = s.quadratic_equation("2x^2-3x-1=0", &mut b)?
    .ok_or(rustmath::Error::Invalid("expected a quadratic equation"))?;
let delta = eq.left.difference(&eq.right, &mut b)?;
assert_eq!(delta.discriminant(&mut b)?, Rational::from(17));
let (_, answer) = eq.isolated_roots(&Rational::ratio(3, 4)?, &Rational::ratio(17, 16)?, &mut b)?;
let checked = s.run(Query::compare(Goal::Solutions, &eq.source, &answer), &mut b)?;
assert_eq!(checked.conclusion().status, Status::Certified);
# Ok::<(), rustmath::Error>(())
```
