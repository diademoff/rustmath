# What a RustMath certificate establishes

A request determines a claim. A producer proposes evidence. The independent
`math-cert` checker receives **both** the expected claim from the caller and
the evidence from the producer. Equality with a claim reconstructed solely
from the received certificate would let the producer change the question.

## Checker isolation

Current certificate programs are checked by `math-cert`. The Rust API
retains a private constructor for replayed results. The historical
envelope decoders, topic-specific verifiers and their Lean exporter
live in `math-cert-legacy`. That crate imports exact arithmetic and the
duplicate-key guard from the current checker. The reverse dependency
is forbidden. Current endpoints reject historical certificates.

`make layers` checks the source roots, dependency directions, external
dependency allowlist, source inclusion and exact arithmetic boundaries.
`make replay-isolation` copies only `math-cert` to a fresh temporary
workspace, verifies locked package identities and builds and runs its
tests offline. Populate the usual Cargo dependency cache first.
Run `cargo test --locked -p math-cert-legacy` for historical conformance.
The application trace verifier remains a separate trust boundary.

### Keeping the checker small

The producer selects substitutions, constructs projections and searches
for separating intervals. New reductions should carry enough evidence
for a local check against the original program. State the identity, its
side conditions, the coverage argument and the behavior at excluded
inputs. Reuse an existing rule whenever possible. A missing premise is
a failed proof, never an undefined mathematical value. Do not retry an
older decision procedure after a failed check.

Track production Rust lines in the complete checker and its dependency
closure alongside accepted claims, witness bytes and verification work.
Count linked or generated checking logic wherever it lives. Retire the
superseded acceptance path once adversarial, independent and regression
tests cover the replacement. The current checker still reconstructs a
number of logarithmic and exponential reductions. These remain trusted.

## Results and coverage

| Result | Meaning |
| --- | --- |
| `Certified` | The independent checker replayed evidence for the bound claim and its stated scope. |
| `Verified` | The legacy trace verifier accepted the solution under its own rules. |
| `Numeric` | A numerical estimate or comparison, with the method and any known error bounds. |
| `Disproved` | An independently checked witness violates the requested statement. |
| `Unknown` | The method could not establish the requested conclusion. Report the reason and any outstanding obligations. |

A certified implication can leave the solution incomplete. A counterexample
to equivalence can coexist with a valid forward implication. An invalid
certificate establishes nothing about the truth of the proposition by itself.
Report the proposed reason independently of the proposition.

## Binding and replay

Bind the original expressions, interpretation, ordered targets, base set,
caller assumptions, domain restrictions, direction, conclusion and requested
coverage. Preserve partial operations in the input even if normalization
eliminates them. Treat all supplied indices, dimensions and coefficients
as untrusted. Reject altered assumptions, unknown fields, duplicate keys,
unrecognized routes and noncanonical rationals. A budget failure stops replay.

The independent checker must derive the necessary obligations from the request.
It may check a polynomial expansion, a nonzero guard, a root count or a sign
table. A producer cannot choose a subset of cells to establish completeness.
A method that proposes an algebraic root also supplies enough evidence to
separate it from other roots and singular points. The checker may rely on
exact integer arithmetic and bounded data decoding. It must not import
search, parsing, rendering, application or external algebra code.

The mathematical claim is structured data inside this boundary. The parser
and the conversion from LaTeX into the expected claim are separate parts of
the end-to-end trust boundary. Expose the interpretation to the caller.
A transport field containing evidence is never another mathematical input
language.

## Statements, transformations and chains

For partial expressions compare definedness and values. For predicates
distinguish equality of three-valued truth (true, false, undefined) from
equality of their solution sets. On the common domain, report the excluded
points even when two values agree everywhere else.

For a proposed solution `A` to `P`, prove both inclusions under the initial
premises. `P ⇒ A` rules out lost solutions. `A ⇒ P` rules out extraneous
candidates. In `x² = x`, division by `x` must account for zero. Squaring
`x = 1` gives valid candidates in the forward direction. The reverse check
removes `−1`. Neither an empty answer nor an identity waives a domain check.

A proof graph may use only justified facts in the current scope or its
ancestors. Check the rule actually claimed, the order of its premises and
coverage of cases. A discarded branch requires a proof of impossibility.
Record the first invalid step and recheck all dependent conclusions after
a change. A proposed repair must pass the same checks as a submitted step.

On a section each mathematical obligation binds the full original
system and coordinate order. The guard of an edge extends only the
child's premises. Coverage and exclusion are checked in the parent's
scope. A candidate is extraneous if any admitted cell on any chart
satisfies the candidate but fails the source. Two points with the same
value of one coordinate can differ on another component. The native
reviewer constructs the obligations and checks the graph structure.
Each individual section certificate independently proves its bound
claim. Checking just the endpoint cannot establish the intervening rules.

## Whole derivation replay

The version 1 **derivation envelope** contains the expanded `submission` and
an ordered array of mathematical `leaves`. Each leaf has its own certificate
format and version. Supply the expected submission and context separately.
The decoder rejects duplicate keys, unexpected or missing fields, wrong
versions and differences in the declared graph. No stored verdict grants
permission to follow an edge.

1. Rebuild the graph from the expected input. Bind the operands, rule
   arguments, guards and answer to one ambient space.
2. Check root coverage if required. Visit links in submission order. A
   step consumes its comparison then the obligations demanded by its
   rule. A filter consumes candidate inclusion then agreement with the
   original solutions. An exclusion consumes its parent implication.
3. Recompute blocked descendants and consume no evidence for them.
   Check each successful parent's case coverage before its children.
4. Check assembly against any supplied answer. Always compare the original
   with the final answer independently, even after an earlier failure.
   Require exact exhaustion of the evidence under a shared budget.

For a guarded rewrite or rational derivative, first compare the domain
of the source with the domain of the proposed value restricted by all
guards. This comparison uses only the original premises. If the domains
agree and are inhabited, consume a second leaf under the guards for strict
equality or the rational derivative. Otherwise a second leaf is surplus.
A derivative on an empty source domain remains unresolved.

The Rust graph interpreter constructs the obligations and composes their
results. This part of the trust boundary is shared by production and replay.
`math-cert` checks each real-line or section leaf against the reconstructed
request without invoking the producer. The envelope certifies the verdict
about the expanded mathematics. Program expansion, a natural-language
interpretation and the choice of a suggested repair are outside that claim.
A repair must carry its own verified derivation.

## Version 3 real-line replay

`math_cert::real::verify_json` takes a separately constructed `Request`,
the certificate JSON and replay limits. `verify_with` accepts a decoded
envelope and a budget callback. `replay_with` derives a report from the
expected request and a proposed witness. Only replayed rows and decisions
are authoritative. JSON input is limited to 1 MiB and 64 nesting levels.
The envelope contains `version`, `request`, `witness` and `report`. The
request fixes the interpretation, real variable, goal, original programs
and assumptions. Programs are flat with backward edges, a single final
root and no unreachable instructions. Coefficients use reduced rationals
in ascending power order.

All envelopes using `math_cert::real::VERSION` require version 3, including
point evaluation, rational function analysis, bounds and sections. Reissue
older envelopes from the original question. Affine-space certificates
use their own version number. The optional `witness.power_images` array
is omitted when empty. A proof that needs a projection must supply it.
The optional `witness.levels` array supplies [root coordinates](#checked-root-coordinates).
The optional `witness.scales` array supplies [exponent multipliers](#affine-relations-between-exponents).
The optional `witness.power_relations` array supplies [relations between powers](#relations-between-powers).
The optional `witness.quadratics` array supplies [quadratic constants](#quadratic-constants).
Reissue proofs that relied on implicit levels, multipliers, base alignment
or extraction of quadratic constants in exponential and logarithmic reductions.

For `derivative` the checker first reconstructs an unreduced rational
pair `P,Q` and its original exclusions. It computes the polynomials
`P'Q−PQ'` and `Q²` independently, then compares this quotient to the
candidate on every admitted cell. The domains must agree. Restricting
the comparison to an isolated point does not make the variable constant.
A sign guard from an even root in the source precludes this open-domain rule.
The producer numbers instructions in head-first, left-to-right postorder,
independent of insertion order or unused nodes in a producer arena.

Real comparisons accept rational functions and compositions of
negation, absolute value and rational powers. Arithmetic can also
combine [same-base fractional powers](#same-base-fractional-powers)
and [square roots](#arithmetic-with-square-roots). Write a constant
exponent as `p/q` in lowest terms with `q > 0`. For a negative base
the denominator must be odd. In that case the numerator determines
the sign. Zero is allowed only for `p > 0`. An indexed root requires
a positive integer degree. The domain of each intermediate result
survives composition. In particular `(x^(2/3))^(3/2)` equals `|x|`
and `(sqrt(x))^2` still excludes negative inputs. Membership,
comparisons and logical combinations use three-valued logic.
A point enters the context only if every premise is true.

1. Check that the supplied monic polynomial is square-free. Count its
   real roots by the change in Sturm variations from negative to positive
   infinity. Each strictly ordered, disjoint rational point or isolating
   interval has to contain a root. Intervals require a sign change for
   both the polynomial and the proposed monic factor. Check divisibility.
   Equality with the global count establishes unique and complete coverage.
2. Reconstruct each operation from the original terms, including guards
   for divisors and powers. For every nonconstant polynomial needed for a
   sign, prove that its square-free part divides the supplied polynomial.
   A change of sign of that part across an isolator detects zeros even at
   repeated roots of the original polynomial.
3. Compute signs at boundaries and in every open cell. Compare signs
   before comparing [magnitudes of powers](#magnitudes-of-real-powers). Recompute the entire report,
   including the first counterexample. An inconsistent context or an
   empty common domain gets a separate decision.
4. `sign` and `solve` cover one scalar or predicate. `strict` includes
   definedness. `common` requires a nonempty overlap. `solutions` compares
   truth sets and `implies` checks inclusion in the stated direction.
   The report for `solve` establishes the complete set of true cells.
   Conversion of this set to display text is outside the checker.

For background on separating untrusted root search from checked real
arithmetic, see [Li, Passmore and Paulson](https://arxiv.org/abs/1506.08238).
This route uses a common square-free cover and rational sign tests.
Real-line replay is implemented in Rust. The following Lean models justify
the semantic translation used by the exporter at the mathematical level.

### The global root count

Replay starts with the entire proposed basis. For a rational point
`q` take `x - q`. For a box take its submitted defining polynomial.
When this is a proper divisor of the remaining polynomial, divide
exactly, require a constant gcd with the quotient and count the
divisor's real roots by Sturm variations. Continue on the quotient.
Otherwise leave the remainder intact. In either case check the point
or box against the original basis.

Finally count every real root of the remaining polynomial. Each
count checks square-freeness by the last nonzero remainder of the
polynomial and its derivative. Together with the gcd checks this
also excludes repeated factors without real roots. The sum counts all
distinct real roots of the original basis. Each disjoint point or
box contains at least one root, so equality with the number of
points and boxes proves uniqueness and coverage.

### Magnitudes of real powers

Keep the rational bases and the effect of each operation on their
signs. Multiply exponents only on the absolute values, moving a
negative exponent to the reciprocal after excluding zero. When an
integral exponent gives the signs of a rational power or its negation
on every allowed branch, arithmetic can continue on that rational
expression with all previous exclusions intact.

If both outputs have the same nonzero sign, reduce the ratio of
their positive magnitude exponents to `a/b`. For bases `P/Q` and
`R/S` compare the magnitudes of `U = P^a S^b` and `V = R^b Q^a`.
With `e = sign(UV)`, the difference of those magnitudes has sign
`sign(U) sign(U - e V)`. Reverse it for two negative outputs.
A cover can need both the sum and the difference. The checker
chooses the necessary signs on each cell with the original,
unreduced denominators.

For unequal powers of a shared magnitude, the sign of the difference
of the magnitudes is the product of the signs of `a-b`, `P-Q` and
`P+Q`. With inverse magnitudes the exponent difference becomes the
positive sum `a+b`. Replay checks `PS = ±RQ` or `PR = ±QS` as
a polynomial identity before applying the corresponding rule.
This avoids expanding large coprime powers. Both original domains
and the tests at zero still apply.

For a nonzero constant base opposite exponent `a`, let `k = gcd(a,2)`.
If the constant magnitude has a rational `(a/k)`-th root, replacing it
by that root and `a` by `k` preserves order and parity. Replay checks
the powers of integer floor roots of the reduced numerator and
denominator. For example `x^(4/3) = 4` needs the quadratic boundary
`x² - 8` instead of a quartic. Failure to find such a root leaves
the full comparison subject to the arithmetic limits.

Nonconstant integer powers above the expansion cap (`|p| > 32` or
`deg(base) * |p| > 64`) stay deferred in power form instead of expanding
to a high-degree polynomial. Comparisons against `0`, `±1`, or shared
and inverse magnitudes reduce directly via parity and unit roots, while
unreduced comparisons against other nonunit constants reject cleanly.
Opaque scalars (deferred high powers and non-dyadic roots) combine in
linear combinations without entering the quadratic radical tower.

### Arithmetic with square roots

A quotient `A/B` can use previously constructed real radicals. Introduce
`z² = AB` for `sqrt(A/B)` and `z² = A²` for `|A/B|`, with result `z/B`.
Reject a zero denominator and require `A/B ≥ 0` for the square root.
Choose the sign of a nonzero `z` to match `B`. Only generators with
equal formal squares **and** equal formal denominators can share this
orientation. The original domain conditions of both uses still apply.

Products reduce using each square relation, in descending order of
the generators. Keep explicit denominators through division. Conjugate
factors can vanish on the chosen branch, so multiplying both parts of
a quotient by such a factor could lose valid points.

To sign `U + Vz` first sign `U` and `Vz` in each cell. With opposite
nonzero signs the result is

`sign(U) sign(U² - G V²)`, where `G = z²`.

This follows from comparing the two absolute values. The difference
of squares uses only earlier generators, so recursion ends at rational
polynomials. A zero difference then gives exact cancellation, including
on open cells. The argument does not require the generators to be
algebraically independent or each formal extension to be a field.

The producer multiplies sparse coefficient maps and proposes cuts.
Replay uses dense coefficient blocks, checks the necessary polynomial
signs and selects the branches from the input. It can reject a cover
for missing a sign change even when no solution endpoint was omitted.
Arithmetic currently admits up to six generators per combined expression
and is subject to the same resource limits as other real claims.

### Quadratic constants

The producer selects the field, extracts square factors and attempts to
denest radicals. A candidate is a tuple `(a,b,d,power)` with canonical
rational `a,b`. At most 32 tuples are allowed in strictly increasing
lexicographic order by those fields, with an absent power sorting first.
Two different tuples can represent the same number.

With no `power` the candidate is the coefficient `a + b√d` of either
sign. Require `b ≠ 0` and a nonsquare integer `2 ≤ d ≤ 10000`. This
makes the coordinates unique for fixed `d` and gives every nonzero
field element a nonzero norm. With `power = [p,q]` this element is a
generator greater than one with `a ≠ 0`. The pair `(|p|,q)` is reduced
and each entry belongs to `{1,2,4}`. A rational square or fourth root
can also use `d = 1, b = 0, a > 0, a ≠ 1, p = 1` and `q = 2` or `4`.

For each use as a base the checker first proves the original value `v`
positive everywhere. For coefficients it checks definedness and takes
`p = q = 1`. In the proposed field compute
`A + B√d = (a + b√d)^p` exactly. On every open interval and boundary
the checker proves both

- `sign(v^q − A) = sign(B)`
- `(v^q − A)^2 = B²d`.

For `B = 0` the first condition already proves equality. Otherwise the
sign selects the required conjugate. For even `q` positivity selects
the root. These tests use the original algebraic value and the existing
sign rules. A failed match supplies no fact about the expression.
Different radicands can prevent alignment and never prove inequality.

For distinct normalized generators `α,β > 1` in the same field, a
positive `p/q` from `scales` can propose `α = γ^p` and `β = γ^q`.
The producer uses exact comparisons in the chosen embedding to divide
the larger residual by the smaller. It tracks the exponents of the
original pair in the two residuals. The matrix starts at the identity
and each division adds one column to the other. When the residuals
agree, row sums give the powers. The determinant stays one, so those
powers are coprime.

The checker instead starts at `(p,α),(q,β)`. With the larger integer
first, replace `(i,x)` by `(i−j,x/y)`. Division uses the signed field
norm. Each quotient must exceed one. At equal integers require both
to be one and the residuals to be identical. Reversing the operations
proves both original powers. At most 15 divisions are needed for a
candidate. The same identity converts logarithms by dividing by the
respective powers. Exponent and argument domains still apply.

### Same-base fractional powers

Rational arithmetic on fractional powers of one rational base `H(x)` is
represented separately on the three sign regions `H > 0`, `H < 0` and
`H = 0` using `u = |H(x)|^(1/k) > 0`, with common root index `k ≤ 16`
and branch polynomial degree at most 16. Cancelled denominator factors
stay in explicit per-branch guards so domain holes and even-root
exclusions survive algebraic cancellation.

Bases related by `H₂ = c H₁^(±m)` (`1 ≤ m ≤ 16`) align symmetrically when
`|c|^(1/q)` is rational, preserving even/odd sign parity on `H₁ < 0`.
Plain rational terms embed through the Möbius inverse when
`max(deg A, deg B) = 1` or by exact polynomial decomposition when `H`
is a polynomial of degree at least 2. Expressions whose index is a power
of two at least 2 promote into the quadratic radical tower when combined
with unrelated square roots, and same-base expressions also serve as
algebraic operands of logarithms.

For a nonzero polynomial `P(u)` on an active branch, remove powers of
`u` and let `S` be its monic square-free part. If there are no positive
roots, the sign at zero of the stripped polynomial suffices. For constant
`|H| > 0` a Sturm–Tarski query evaluates the sign directly at the unique
positive root of `u^k − |H|`.

Otherwise the producer proposes a power image. For example, the roots
of `(u−1)(u−2)` map to 1 and 8 under cubing. A valid entry is

```json
{"index":3,"source":["2","-3","1"],"image":["8","-9","1"],"separators":["3/2"]}
```

Replay binds the key `(index, source)` to the independently reconstructed
`(k, S)` and rejects duplicate keys. It checks divisibility
`S(u) | M(u^k)` for the supplied monic square-free image `M`. This permits
extra image roots, for example from the negative or complex branches.
The positive rational separators `s` must be strictly increasing. Signs
of `M` must alternate at zero, successive `s^k` and positive infinity.
The Sturm count of distinct positive roots must equal the number of
intervals. Each interval consequently contains exactly one image root
and its preimage contains at most one positive root of `S`.

The checker verifies coverage of the homogeneous substitution for
`M(|H(x)|)` and accounts for the denominator sign at odd degree. Exact
comparisons with `s^k` locate the sample, including at algebraic boundaries.
A zero of the image is a true zero only when `S` changes sign between
the corresponding endpoints. Otherwise the matching image sign selects
the side of the root. The original polynomial supplies the sign there,
preserving even multiplicities. On a connected open cell the sign persists
by continuity and coverage. If the image vanishes throughout the cell,
`|H|` is continuous with finite range and hence constant.

### Order of real logarithms

A logarithm contributes one factor `ln A` above the fraction bar and,
for an explicit base, one `ln B` below it. On each cell replay checks
`A > 0`, `B > 0`, `B ≠ 1` and the original algebraic domains. A quotient
also requires its entire divisor to be defined and nonzero. The sign of
`ln A` is the sign of `A − 1` when `A > 0`. These tests run before
cancelling any factor. For example, `ln(x) / ln(x)` has a hole at 1.

When two defined values have different signs, that decides the order.
When both vanish, they agree. For a common nonzero sign `s` the sign of
`L − R` is `s` times the sign of `L/R − 1`. In this last case all
logarithmic factors are nonzero. Matching arguments cancel. Positive
rational constants with a common primitive rational root also cancel,
leaving an exact rational scale. Replay obtains that root by repeated
exact extraction on the numerator and denominator. Reciprocation
changes the sign of the associated exponent.

Suppose the remaining ratio is `(p/q) ln U / ln V` with `q > 0`.
Then `L/R − 1` has the sign of `(U^p − V^q) ln V`. For `p < 0` the
first factor can be replaced by `1 − U^|p| V^q`. Replay compares the
powers on the same algebraic cover and retains the original signs
and domains. The rule does not require approximate logarithms or a
numerical tolerance. A general sum of logarithms may still require
another rule.

### Relations between powers

For logarithm arguments `A = a/b` and `B = c/d` the producer can
suggest an integer triple `[p,k,q]` for `A^q = base^k B^p`. The
optional list has at most 16 entries in strictly increasing
lexicographic order. It requires `1 ≤ |p|, q ≤ 16`, and the identity
`[1,0,1]` is always tried and omitted from the list.

A nonzero shift `k` is checked differently by the base. Against a
primitive rational base `r` the shift is bounded by `|k| ≤ 64` and
replay computes the exact rational `r^k`. Against a plain rational
variable base the arguments and base are plain rational functions, so
replay bounds the shift by `|k| ≤ 16` and checks the exact rational
identity `A^q = B^p base^k` with no constant multiplier. A stray
constant factor such as `2x^5(5−x)^2` in place of `x^5(5−x)^2`
therefore fails the identity.

For negative `p` first exchange `c` and `d`. Replay then checks
that `a^q d^|p| − base^k b^q c^|p|` (clearing negative `k` onto the
left side when `base` is variable) is identically zero on a nonempty
joint domain. This yields `log_base A = (p log_base B + k)/q` on the
common positive domain.
For example `A = 1/(2x²)` and `B = 2x³` give `[−2,−1,3]` at
`r = 2`. Converting the result to base 4 halves the constant shift.
The sign and domain checks on the original arguments, bases and
divisors still apply. In particular squaring does not justify
`ln(x²) = 2 ln x` at negative `x`.

Unshifted pairs can also propose powers for positive bases. In
`log_B A` the checker can instead compute `A^q/B^p` and independently
establish a constant multiplier. For a comparison with a variable
power, replay reduces `p/q` only after checking the identity.
An extra hint never establishes a relation by itself.

Two variable bases `b1` and `b2` align through the reciprocal
coordinate `t = log_{b1}(b2)`. The two coordinates become
`(p t + k)/q` and `(u/t + j)/s`, so the reciprocal change of
coordinates records `t ≠ 0` (equivalently `b2 ≠ 1`) as a guard while
the original domains `b1 > 0`, `b1 ≠ 1`, `b2 > 0`, `b2 ≠ 1` and
`A, B > 0` remain. For example `log_x(x^5(5−x)^2)` and
`log_{5−x}((5−x)^3 x^2)` align to `5 + 2t` and `3 + 2/t`, whose sum
is 12 exactly when `t = 1`, that is `x = 5/2` on
`(0,1) ∪ (1,4) ∪ (4,5)`.

For a nonconstant reduced rational function `F` write
`h(F) = max(deg numerator, deg denominator)`. Raising it to a
nonzero integer power `n` multiplies this quantity by `|n|`.
Thus `q h(A) = |p| h(B)`. The producer uses this equality even for
equal numerator and denominator degrees. The checker has no
dependency on this search.

### Guarded polynomial fractions

Fractional powers on nonzero branches, rational and quadratic
exponentials, and logarithms share one set of fraction rules. In a
coordinate `t` write a value as `n(t)/d(t)`. Keep the original domain
of the coordinate and both operands. Every guard is a polynomial
required to be nonzero. A denominator or guard that vanishes identically
excludes the branch.

On division `(a/b)/(c/d)=ad/(bc)` keep `d` as a guard. The new
denominator enforces `c ≠ 0`. Before cancelling, retain the gcd as
a guard, including `gcd(0,d)`. This also covers a negative power
after inversion. A zeroth power requires the original numerator and
denominator to be nonzero. The residual denominator is monic.

A factor `t` can be dropped from a guard on a strictly positive branch.
For `t=log_b s` it excludes `s=1` and must remain. Replacing a positive
exponential coordinate by `t^k` requires the support of every guard
as well as the numerator and denominator to lie in multiples of `k`.
Check guards, then the denominator, then the numerator. An unproved
sign on an active cell stops replay. A proved pole excludes that cell.

### Affine relations between exponents

To align positive bases, the producer can propose nonzero rational
multipliers in `scales`. They are canonical, strictly increasing and
have numerator magnitude and denominator at most 16. The checker
reuses these proposals across relations and [quadratic bases](#quadratic-constants).
For each pair `f,g` it needs
an identity `g=a f+b`. Given `a` it computes `g−a f` using its own
arithmetic and requires a rational constant `b`. The difference must
be defined on the entire intersection of the original domains.

For instance, `16^√x` and `3^√x` can be written using exponents
`f=4√x` and `g=√x`. With `a=1/4` the difference is identically zero
on `x ≥ 0`. Division by `f` would miss the equality at `x=0`. The
proposed multiplier cannot declare an intercept, remove a pole or
supply any cell sign. Each use retains the original domain and
separately checks the base and exponent arithmetic.

For square roots with proportional radicands, the producer may use the
positive rational square root of the leading coefficient ratio. It
checks every coefficient of the radicands and the common square-root
branch before proposing a slope. The checker retains both generators.
When the denominator of `g−a f` is a plain polynomial, the checker
separates the rational term of its numerator. The other terms must
sum to zero on every defined cell, including isolated points. The
existing radical sign calculation distinguishes equal and opposite
branches before squaring. A zero norm alone is insufficient. Reducing
the remaining polynomial fraction must give one rational constant
across the whole common domain.

### Sums of positive powers

After collecting like terms, keep every original domain restriction,
including those of terms with zero net weight. For rational bases
`r_i > 0` first prove `e_i = a_i f + b_i` as above. Write `d` for the
least common multiple of the slope denominators. For an integer `h`
with `j_i = b_i − h a_i` integral, set

```text
t = (f+h)/d
R_i = r_i^(d a_i)
w_i = c_i r_i^j_i
sum c_i r_i^e_i = sum w_i R_i^t.
```

An algebraic constant uses `R_i = 1`. The checker verifies each
relation before raising a base to the resulting integral powers.
It keeps the origin of each input exponent until the joint change of
variable. Moving individual offsets into the coefficients earlier can
obscure a common zero.

If the base ratios to the smallest base `L` are integral powers of a
single primitive `r > 1`, check all those indices exactly. Divide the
indices by their common divisor `g` and add coefficients of equal
index. This gives `L^t P(r^(g t))`. The positive factor remains part
of the value for subsequent operations. The polynomial uses the
existing level and root count checks. If all bases agree the
polynomial is constant.

Otherwise, group equal bases and order them increasingly. At `t < 0`
the partial sums `S_k = w_1 + ... + w_k` give the identity

```text
sum w_i R_i^t = S_n R_n^t + sum_{k<n} S_k (R_k^t − R_(k+1)^t).
```

Each factor of a partial sum is strictly positive. If all nonzero
partial sums have one sign it determines the sign of the sum. All
zero gives zero. At `t > 0` reverse the order. At `t = 0` use the
total weight. For example, `7^t − 5^t + 3^t − 2^t` has the sign of
`t`. A mixed sum outside this family can still be checked cell by cell
when all its nonzero terms have the same sign.

A nonzero rational `h` in `levels` can move this test to a new
origin. Let `L` be the smallest base left after collecting terms
and discarding zero coefficients. For `h = p/q` replay checks exact
positive rational `q`-th roots of `R_i/L`, then raises those roots
to `p`. Only the ratios need rational powers. Write

```text
sum w_i R_i^t = L^t sum v_i (R_i/L)^(t−h),   v_i = w_i (R_i/L)^h.
```

At least one partial sum must be nonzero and all nonzero partial
sums must share one sign. If the total is zero, the reverse partial
sums have the opposite sign. Thus `3^t + 4^t − 5^t` changes sign
exactly at `h = 2`. Replay checks `t − h` on the original domain,
so `t = x² − 2` gives two solutions and `t = 1/x` retains the hole
at zero. Integer powers of a sum can use its sign, parity and zero
set. Zero and negative exponents require nonzero inputs.

If the total is nonzero, check the partial sums in reverse order
as well. When both orders pass, the sign of the total holds on the
entire domain. For example, `15·2^t − 10·3^t + 6·5^t` has weights
`15, −15, 15` at `h = 1` after division by `2^t`. Both orders prove
strict positivity. Reducing the last coefficient to 1 would still
pass the forward test, but the expression is negative at 2.

The producer may take the greatest common divisor `D` of the maximal
integer powers in the nonunit ratios. A reduced denominator `q` of
any rational translation with rational weights must divide `D`.
This follows by comparing the exponents in each numerator and
denominator. Apply summation by parts separately to every prefix.
If all forward partial sums have the required weak sign at `h`, they
also do at every smaller level. Reverse feasibility persists at
larger levels. The producer uses bisection on `k/D` to find a level
where both hold. Replay only checks the proposed level.

### Shifted heterogeneous sums

For a linear combination `sum_i T_i(x)` outside the single-family
exponential rule, replay checks exact rational shift tuples
`(a_0, ..., a_{k-1})` with each `a_i` drawn from `{0} ∪ levels` and
exact rational residual `R = sum_i a_i`. On the joint domain `valid`,

```text
sum_i T_i(x) = R + sum_i (T_i(x) - a_i).
```

For each cell where `valid` holds, if `R` and every shifted term
`T_i(x) - a_i` have certified non-conflicting signs, their common sign
determines the sign of the sum on that cell. A zero sign requires both
`R = 0` and every `T_i(x) - a_i = 0`. For a term `c * E_i(x)` with a
nonzero constant rational factor `c` and an atomic transcendental or
opaque-power factor `E_i`, replay verifies `sign(c) * sign(E_i(x) - a_i/c)`
through the direct non-recursive comparison of `E_i` against `a_i/c`,
keeping the definedness mask of both `c` and `E_i`. After the unshifted
`(0, ..., 0)` pass, replay anchors tuples at partition boundaries (and
pairs from `{0} ∪ levels` when `k = 2` and the pool has at most 32
entries). Different cells may use different verified tuples, and any
valid cell left undecided fails closed with `TranscendentalSignUnproved`.

To compare `s N / D` with a term `C`, replay may form
`(s N − C D) / D`. This requires the exact factors, including the
sign `s`. A record retaining only the parity of a power cannot
justify this identity. When a quotient is stored as a positive
exponential scale times a ratio of polynomials, keep that scale on
the numerator. Check the original domain before expanding the
denominator into a sum. The denominator remains in the computation.
Its sign and its zeros are checked on each cell, even when the new
numerator vanishes identically. Reversing the subtraction reverses
the new numerator. All original domains remain in force.

A product in the exponent can use `b^(s u L) = (b^L)^(s u)`
when both steps have a checked positive constant base. Here `u` is
algebraic, `L` a logarithmic expression and `s` the sign of the
product. If `L` reduces to a rational constant it can also scale `u`
directly. Replay checks the domain of the entire original exponent.
For example `2^((x−1) ln(x)/ln(x))` is still undefined at `1`.

An inconclusive sign test returns `TranscendentalSignUnproved`. The solver
reports this as unsupported when trying its own partition. Verification
of external evidence rejects it. A missing sign boundary, malformed
witness or exhausted budget remains a separate failure.

### Checked root coordinates

The producer lists candidate nonzero rational levels `q` as canonical
strings in strictly increasing order. The numerator has magnitude at
most 256 and the denominator is at most 16. Zero is implicit. Different
polynomials can use the same list. Replay checks each polynomial
independently, including denominators and pre-cancellation guards.

For a polynomial `P(z)` of a logarithm, test `z=q`. For an exponential
`z=r^f` with normalized base `r>1`, test `z=r^q` at integer levels.
Replay uses `|q| ≤ 128` for rational bases and `|q| ≤ 16` for quadratic
irrational bases, subject to arithmetic limits. These maps are injective.
An exact hit must pass substitution. Its multiplicity is the order
of the first nonzero derivative of `P` there.

For a rational exponential base, `q = k + 1/2` can also label the
**open interval** `(r^k, r^(k+1))`. The label makes no assertion
about the value at the midpoint. Both integer exponents must be in
range. At each end evaluate successive derivatives of `P` starting
with order zero. The first nonzero sign gives the right-hand sign.
At the upper end reverse this sign for odd order to get the left-hand
sign. Only a change of sign between the two interiors counts as a hit.
It proves at least one root inside. The open intervals are pairwise
disjoint and contain no integer-power hit. Thus reaching the independent
root count below proves there is exactly one distinct root in each
accepted interval. Its multiplicity is odd.

On every cell where `f` is defined, prove `f ≤ k` or `f ≥ k+1` by
both endpoint comparisons. The sign of the difference from the
interior root is respectively negative or positive. Endpoints themselves
can be separate roots, including repeated ones. If the exponent enters
the gap, this inference is unavailable. The solver can still compare
an absolute value through its square when the unresolved branch's
possible zeros do not affect that comparison. It cannot infer strict
positivity from the branch alone.

For nonzero rational polynomials the checker counts distinct roots by
Sturm on the real line for a logarithm and on the positive half-line
for an exponential. At `0+` use the first nonzero coefficient of each
chain member. For `P=A+√d C` over a real quadratic field, take the
square-free part `G` of `A²−dC²` and set `H=AC`. At each positive
root of `G` the required factor vanishes exactly when `H ≤ 0`.
The number of roots belonging only to the conjugate is

`(TaQ(H,G) + TaQ(H²,G)) / 2`,

where the queries sum signs over distinct positive roots of `G`.
Subtract that number from `TaQ(1,G)`. For example, when `r=2+√2`
and `P=z−r`, the other positive root `2−√2` needs no power level.

The number of distinct hits must reach this independent count. Start
with the sign of the leading coefficient and multiply by the sign of
each difference from a root raised to its multiplicity. For powers
this uses the exact level or the two endpoint comparisons. For logarithms it accounts
for the direction of the base. This gives zero at roots of either
parity and preserves the original domain. A missing root or a failed
comparison prevents certification. No factor search runs in this rule.

### Rational points in an isolator

For a square-free monic polynomial let `B` be the least common denominator
of its coefficients. Clearing those denominators yields an integer
polynomial with leading coefficient `B`. The [rational root criterion](https://mathweb.ucsd.edu/~asalehig/math100b-21-w-lecturenotes.pdf#page=62)
places every rational root on the grid `k/B`. Given a strict interval
`(l,h)` containing exactly one root, use `floor(l B)` and `ceil(h B)` as
exclusive integer bounds. Every interior index tests a point of the
isolator. The polynomial changes sign once there. Compare against the sign
at `l` since the rounded bound itself could lie on a different root.

The search first tries a continued-fraction candidate when affordable.
An exact substitution is required. Binary search on the grid handles
the remaining cases without enumerating divisors. [RootGrid](../formal/lean/RootGrid.lean)
proves that the model returns only an interior hit. For any interior root
index with a correct sign oracle, a search budget of `n` steps suffices
when the initial index width is at most `2^n`. The lemma assumes oracle
agreement. Replay independently checks proposed points by substitution
and completeness by the global root count. It makes no irreducibility
claim about an isolating polynomial.

### Comparing exact real values

The [Isabelle formalization of algebraic numbers](https://www.isa-afp.org/entries/Algebraic_Numbers.html)
and the [paper by Joosten, Thiemann and Yamada](https://group-mmm.org/~ayamada/JTY2018.pdf)
describe a representation with canonical polynomials. The native library
allows reducible square-free definitions, avoiding the need to factor
over the rationals when comparing roots.

After a Sturm uniqueness test and rational reconstruction, consider two
irrational roots. Disjoint intervals determine order. For overlapping
intervals first locate both roots relative to the endpoints of the
intersection. If both are strictly inside, they coincide exactly when
the polynomial gcd changes sign there. It divides each square-free
definition and can have at most one root in the intersection. Otherwise
rational bisection separates the distinct roots within the available
budget or reports exhaustion.

To evaluate the sign of a polynomial at a selected root, reduce it modulo
the defining polynomial. A common root in the isolator establishes zero.
For a nonzero result, interval Horner evaluation on shrinking intervals
eventually excludes zero. Matching endpoint signs alone would be unsound.
These computations help consumers use an existing proof. They do not
extend the replay boundary or grant a new certificate.

### Square-root enclosures

For a nonnegative rational `n/d` and positive scale `s` let `N = n s²`.
Given a floor square root `a` of the integer quotient `N / d`, the
[SqrtGrid model](../formal/lean/SqrtGrid.lean) proves that `d a² ≤ N`
and `N < d (a+1)²`. It also checks the exact endpoint case and that the
rounded indices differ by at most one. A perfect square after flooring
does not by itself establish equality. The model assumes the local
inequalities characterizing the integer square root.

### Concrete ordered-field proofs

`rustmath::Checked::export_lean` translates a bound, replayed claim into
a standalone Lean 4 declaration using `Std`. The statement quantifies over
a linearly ordered field and a fresh variable `x`. Original names and LaTeX
never become Lean code. Numerals use exact rational coercions. Polynomial
and rational operations appear in the statement before simplification.
Every divisor and every nonpositive power carries its domain restriction.

A predicate is represented by two propositions for truth and falsity.
Both are false when the predicate is undefined. For a conjunction, truth
requires both true inputs and falsity requires either false input. This
retains the three-valued semantics even for a disjunction with an
undefined operand. Only true assumptions admit a point.

- `solve` proves the domain and complete solution set simultaneously.
  `sign` proves the domain and all three sign sets. Each right-hand side
  is assembled from the admitted runs in the replayed table.
- `strict` includes domains. `solutions` and `implies` use the true sets.
  `common` includes a concrete witness for nonempty overlap.
- Refutations produce an existential statement with a checked sample.
  The source proves a failure of the requested relation.
- The exporter requires explicit rational boundaries for rendered sets
  and witnesses. It supports integer literal powers and rational
  expressions. A square root, an absolute value, a formal derivative,
  unresolved evidence or an oversized term fails explicitly.

The generated proof uses [Lean 4.24's grind tactic](https://lean-lang.org/doc/reference/4.24.0/The--grind--tactic/).
Hints instantiate ordered-field laws or prove auxiliary identities
within Lean. The answer is part of the goal. The proof never assumes a
replayed row as an axiom. Search can still fail for an individual file.
Check the artifact with `lean`, inspect the statement against the claim
and examine `#print axioms rustmath_result` following the
[Lean verification guidance](https://lean-lang.org/doc/reference/latest/ValidatingProofs/).

To exercise concrete checks run `RUSTMATH_LEAN_BIN=/path/to/lean cargo test -p rustmath --test ordered_field`.
The suite uses Lean 4.24.0, inspects axiom reports and verifies rejection
of mutations to a sign, endpoint, domain and counterexample. Without the
environment variable these tests cover generation and Rust replay only.
This route does not establish a general correspondence theorem.

### Domain and predicate semantics

[PartialScalar](../formal/lean/PartialScalar.lean) interprets a raw value
and a domain condition as an optional value. It proves that strict
comparison means equality of the resulting partial functions. Common
comparison requires a nonempty overlap and agreement everywhere in it.
The model also relates a strict call to option binding. An undefined
argument poisons a constant call. Binary guards include both operands and
the local restriction, such as a nonzero divisor.

[PredicateSemantics](../formal/lean/PredicateSemantics.lean) proves by
structural induction that paired propositions reproduce the three-valued
tables for negation, conjunction, disjunction, implication and equivalence.
The hypothesis is the correct interpretation of each atomic predicate.
The comparison theorem covers the four relations under true assumptions.
A separate theorem covers the required witness of overlap.

The ordered-field suite checks these models and exercises every row of the
operator and comparison tables through the parser, checker and exporter.
Inputs use true, false and undefined constant equations. Cases with empty
overlap must remain unresolved. The models leave atom interpretation and
correspondence with the running Rust implementation as obligations.

## Version 3 point evaluation

`math_cert::real::image::verify` binds one scalar program, its premises and
a chosen argument. The report itself supplies the witness. It states either
that a premise was not true, that the admitted point was undefined, or that
the result equals a proposed exact number. Every isolated number must have
a monic square-free polynomial and exactly one real root strictly inside
the supplied rational bounds. Neither endpoint may be a root.

`describe_with` constructs the expected point from caller programs for a
rational, a signed square root of a nonnegative rational or a polynomial
in `t` with rational endpoints. This uses the checker's unreduced
arithmetic. Variable denominators are rejected even when they cancel.
Only normalization by nonzero scalar coefficients is allowed in the
polynomial. This step describes the point. Uniqueness is checked during
replay, so a descriptor alone is untrusted.

At an isolated root `r` of `p`, the checker computes signs by the
[Sturm–Tarski theorem](https://arxiv.org/pdf/1506.08238#page=9). It takes the
difference in endpoint variations of the signed remainder sequence for
`p` and `p' h mod p`. The interval contains one root, so this sum gives
the sign of `h(r)`, including zero when only some factors of `p` divide `h`.
Using `h = 1` also counts roots. The original, unreduced expression and
intermediate restrictions are evaluated on this single point.

For an admitted defined value `A(r)/B(r)`, the checker first establishes
`B(r) ≠ 0`. A rational answer `q` requires `A(r) − q B(r) = 0`. An isolated
answer requires strict comparisons with **both** bounds and vanishing
of `B^deg(H) H(A/B)` at `r` for its proposed polynomial `H`. A homogeneous
Horner pass reduces intermediate degrees modulo `p` without division by
`B`. Thus an unrelated pole at a different root cannot invalidate the
claim. Evaluating at a supplied point establishes no assertion about
where that point came from. Retain the original solve certificate when
membership in an earlier solution set matters.

## Version 3 rational function analysis

`math_cert::real::analysis` replays a single scalar sign question on one
joint cover. The producer adds derivative boundaries to the original
domain, zeros and premise boundaries. The checker reads the unreduced
program, retaining all division and power exclusions. The derivative
fragment requires a rational function on an open intrinsic domain.
It excludes even a nested principal square root with a closed endpoint.

Each cell records the truth of all premises, the original function sign
and its derivative sign. An unavailable sign means an intrinsic exclusion,
even if the premises also exclude that cell. If every cell is excluded
intrinsically, `extension` is absent. Otherwise every open cell must be
defined before imposing premises.

On a nonempty intrinsic domain, replay computes the reduced fraction
`A/B` by polynomial GCD and exact division, with monic `B`. It checks
coverage of all roots of `A`, `B` and `A'B − AB'`. On the original
domain the function has sign `sign(A) sign(B)`. The denominator of
the derivative is `B²`, so the numerator alone determines its sign.
The report includes the reduced denominator sign even at excluded points.
An intrinsic exclusion with nonzero reduced denominator is removable.
A zero of the reduced denominator is a pole. The polynomial quotient
of `A` by `B` gives its polynomial part at infinity. See the
[behavior of rational functions](https://openstax.org/books/precalculus-2e/pages/3-7-rational-functions).

Replay binds the full table and the reduced polynomials. Presentation of
intervals and extrema applies the
[first derivative test](https://openstax.org/books/calculus-volume-1/pages/4-5-derivatives-and-the-shape-of-a-graph)
to that table. The checker does not attest to arbitrary natural-language
claims about a graph or to monotonicity across disconnected intervals.

## Version 3 global bounds

`math_cert::real::bounds` checks an empty-domain claim or the exact
infimum and supremum. An infinite bound has its direction fixed by its
position. The wire contains the original request, a variation witness and
the two proposed values. Replay derives all attaining cells. A sender
cannot select a subset of maximizers.

On every admitted open interval the derivative has constant sign. A
nonzero sign rules out interior extrema and leaves only the two limits.
Zero on an interval forces the reduced rational function to be constant.
Every admitted point contributes its actual value, including isolated
points. A deleted point contributes a limit only if an adjacent interval
is in the domain. At a removable hole use the reduced value. At a pole
use the sign of the function on each accessible side separately. At
infinity a constant or zero polynomial part gives the finite limit.
A part of positive degree gives divergence with the verified tail sign.

Each proposed bound must contain all these values and limits on its
permitted side and agree with at least one of them. Equality at an
excluded point or at infinity establishes sharpness, never attainment.
Equality at some *other* included point still counts. For example
`x²(x−1)/(x−1)` on `{−1} ∪ (0,1)` has infimum zero without a minimum
and maximum one attained only at −1.

To compare a finite image `z=A(r)/B(r)` with the sole root of `H`
in `(l,h)`, first compare with both rational endpoints. Inside the box,
the sign of the difference from the root is `sign(H(z)) sign(H(h))`.
The checker has proved uniqueness, nonzero endpoints and a sign change.
It uses the same homogeneous evaluation as point replay, correcting
the sign when `B(r)` is negative and the degree of `H` is odd. Root
search and comparisons of approximate midpoints play no role in replay.

## Version 2 affine spaces

`math_cert::linear` checks a real system with rational coefficients.
The caller supplies the interpreted mode, ordered list of distinct free names
and a program for an equality, a system of equalities or the augmented
matrix `[A | b]`. All names must occur in the list. Matrix entries must be
closed. Every scalar operation must be total and stay affine. In particular
a variable denominator is rejected even inside a term multiplied by zero.

The checker evaluates the original program in coefficient vectors.
Two disjoint kinds of evidence give complete results.

* An empty set requires a rational row `y` with `y A = 0` and `y b = 1`.
* An affine set requires a point `p` satisfying every equation, vectors
  `K` satisfying `A K = 0` and an invertible pivot minor. Its packed
  triangular factors must multiply to that exact minor in the declared
  row and column order. The diagonal of `L` is one and that of `U`
  must be nonzero. For the other columns `F` in increasing order we require
  `p[F] = 0` and `K[F,:] = I`. Any solution with free coordinates `t`
  is then `p + K t`, since the minor fixes every remaining coordinate
  uniquely. Rank zero and a basis with no free coordinates are both allowed.

The [Lean model](../formal/lean/AffineCert.lean) proves local coordinate
recovery for triangular maps, injectivity, the parametrization theorem
and the separator argument. It assumes the checked matrix identities and
the coordinate partition. The byte decoder, the coefficient extraction and
their correspondence to these identities remain outside that proof.

## Version 3 sections

`math_cert::real::section` combines projection and real-line evidence
under one meter. Bind the mode, the original system, its ordered
names, the original premises and the question to the caller's request.
For an affine projection the verifier checks the entire space as above.
It accepts a
line, a point or a contradiction. A plane does not qualify even if the
objective happens to mention a single variable.

For a line, the verified free column `j` identifies a coordinate
`t = x[j]`. From `p[j] = 0` and `v[j] = 1` the map `x = p + v t`
has that coordinate as an inverse. The verifier evaluates each variable
occurrence in the original programs as the polynomial `p[i] + v[i] t`.
All existing definedness checks run on these values. The proof cannot
supply rewritten formulas or choose to drop extra premises.

For a point, evaluation substitutes constants. A separate constraint on
the parameter admits exactly `t = p[0]`. For a contradiction the allowed
set is empty. Apply this mask outside the question, including under
negation. The same sign and comparison machinery then checks solutions,
counterexamples or sharp bounds with attainment. Projected sets refer
to the identified coordinate. The client can recover full vectors by
the inverse map. Rendering and lifting in the caller are outside replay.

A `plane` projection takes exactly two ordered variables. Its
[polynomial identities](ALGEBRA.md#separating-linear-coordinates)
carry an integer shear, a positive power, `ordinate`, `eliminant` and
two arrays `eliminate` and `recover`. Each array has one entry per
equation, followed by ascending powers of `y` and then of `t`.
A zero polynomial is an empty array. Splits, blocks and additional
charts are forbidden here.

The checker builds the original rows in `Q[t][y]` from the source
instructions with `x=t−s y` and `y=y`. Structural dependence on
either variable survives zero coefficients. Variable divisors and
partial powers of the variables cannot enter the polynomial proof.
All scalar coefficients must be everywhere defined. The checker
recomputes the first combination and requires a nonzero constant
in `y`. It takes its square-free part in `t`, checks the second
combination modulo this polynomial and verifies the monic gcd after
substitution in every row. The line witness must cover the roots
of this gcd. Their mask is the entire system domain. The question
and premises are evaluated separately, under the reconstructed map.
`Chart.coordinate` is absent for this synthetic axis.

For a graph, the certificate specifies one column and an ordered list
of bindings. Each original row can be used for at most one binding.
References and reachability are validated before traversal. A computed
node can be shared because a binding can never change. Together the bindings
and an optional final block must cover every remaining column.

- `explicit` specifies a row and a side naming an unbound variable.
  The other side may use only established coordinates. Even an occurrence
  multiplied by zero must be available.
- `linear` specifies a column and a nonempty list of rows. For the new
  variable `y`, recover each residual `A_i y + B_i` by induction on the
  original expression. Sums, differences and negation preserve this
  form. At most one factor of a product may depend on `y` and no divisor
  may depend on it. All other coordinates must already be bound.
  The producer independently obtains the intercept and slope by evaluating
  each side at zero and one.
- `polynomial` names a column and one row. The next coordinate may enter
  through arithmetic and positive integer powers. Divisors can use only
  earlier coordinates. A local `splits` entry supplies the full product.

For a linear binding, first intersect the domains of the earlier
coordinates and both coefficients of every selected row. Impose all
original equalities in already established coordinates. Extra assumptions
and the question must stay outside this step. On this domain, all
coefficients vanish together exactly at the real zeros of the GCD of
their numerators. A zero polynomial GCD leaves the entire domain free.
Replay intersects the GCD with the grid basis and counts real roots
of the remaining square-free factor by Sturm's theorem. No such root
can be omitted. On the allowed mask, each simultaneous zero must be an
explicit rational point. A free fiber over an interval or a required
split at an isolated irrational parameter fails this route.

Every solution satisfies `S y = -T` for `S = Σ A_i²` and `T = Σ A_i B_i`.
At a zero of `S` every slope vanishes. A nonzero intercept rules out
the parameter. If all intercepts also vanish, the entire fiber survives
this binding. For `S≠0` use `-T/S`, or `-B/A` for a single row. The
normal equation alone would allow a spurious midpoint for two
incompatible equations. Replay checks every original equality after
substitution. The ordered-field theorems `eliminate`, `partition` and
`singularNorm` in [Section.lean](../formal/lean/Section.lean) establish
these alternatives given coefficient extraction and domain checks.

A chart may end with a simultaneous `block`. Its `rows` select
distinct unused system rows. Its `left` matrix has one row per
remaining variable in caller order and one column per selected row
in the indicated order. Entries are polynomials in the chart
coordinate, with rational strings in ascending degree order. The
empty list denotes zero. Replay checks each selected row is affine
jointly in the remaining variables, then extracts `A Y − b` directly
from the expression graph. Products of two dependent forms and
division by a dependent form are outside this rule. Even a row
multiplied by zero contributes its original exclusions.

Replay multiplies the forms by `W = left`. It requires the off-diagonal
entries of `W A` to vanish identically and all diagonal entries to be
the same nonzero rational function `d`. It derives `v = W b` itself.
The regular candidate `Y=v/d` includes the guard `d ≠ 0`. All original
rows still have to hold. The checker counts and identifies every
admissible common zero of the numerators of `d` and `v` before division.
For each such zero, `free` identifies one previously unbound column
for a new fiber. Its `binding` equals the length of the scalar prefix.
The child freezes that prefix and must account for the remaining
columns under the same rules. No assumption on the question can hide
a missing fiber. The `blockCover` lemma in `Section.lean` proves
the underlying case split given the multiplier identity and the
equivalence on the exceptional fibers.

For a polynomial binding, replay recovers every coefficient of the
original residual `F(t,Y)` by structural arithmetic. Trailing zero
coefficients retain their domains. The producer uses integer samples and
[interpolation](ALGEBRA.md#products-in-two-orientations).
Replay expands the proposed product

```text
c(t) ∏ (vᵢ(t)Y − uᵢ(t))^(mᵢ) ∏ (Pⱼ(Y)t − Qⱼ(Y))^(nⱼ)
```

and checks every coefficient against `F` after cross multiplication.
The coefficient of `Y^k` in a reverse factor is `Pⱼₖ t − Qⱼₖ`.
Every multiplicity is positive, each pair is coprime and each denominator
is monic. Reverse factors must have degree at least two in `Y`.
The checker rejects an extra pole of the overall coefficient `c` on
the allowed mask. The source domain remains authoritative even if the
witness has a smaller denominator.

A zero of `c` requires a free fiber. At other points each direct factor
yields `Y=uᵢ(t)/vᵢ(t)`, and each reverse factor yields `t=Qⱼ(Y)/Pⱼ(Y)`
where its denominator is nonzero. Coprimality rules out simultaneous
zeros within each pair. A point belongs to the first vanishing factor
in the concatenated order. Test each earlier polynomial residual at
the new coordinates. For example, `(tY−1)(t−Y²)` retains `(0,0)`
on the second graph even though the first has a pole there. Repeated
factors use multiplicity. Identical sibling graphs are rejected.

A reverse choice makes `Y` the new coordinate. The checker works
backwards from it through the selected changes of parameter, keeping
all poles. It then evaluates the bindings forwards from the last
fixed fiber or the original axis. Earlier products use the immutable
identity checked in the parent and evaluate both polynomials of each
ratio at the same homogeneous degree. Earlier regular linear pivots
remain regular. Their free fibers were already required in the parent.
Original equations and the question are checked again on the new
partition. No witness can supply alternative prefix definitions.

`productZero`, `uniqueOwner`, `productCover`, `mixedCover` and
`uniqueMixed` in [Section.lean](../formal/lean/Section.lean) prove the
pointwise partition given the product identity and nonvanishing of each
pair. `changeAxis` proves the two inverse laws for the new coordinate
through a partial map into the preceding chart.

Each free fiber creates a chart with the newly bound variable as
coordinate. Before division, evaluate the entire prefix at that rational
point. Carry forward those exact values, the used rows and the position
of the next binding. Begin a fresh line with empty expression caches.
The parent omits that parameter, including the point where a simplified
quotient might have met the fiber. Theorems `cover` and `disjointFibers`
justify the local split using the inverse laws of the prefix chart.

Replay reconstructs the queue breadth first in binding order. For a
product the parent follows direct factor zero, with an empty regular
domain if no direct factor exists. In this case the parent checks
the remaining binding references without requesting further splits.
Its zero placeholders belong only to the empty domain. The children
continue from the actual prefix. The queue receives the remaining
direct factors, then the reverse factors, then the required free fibers
in increasing parameter order. The original chart has index zero. Each entry of `branches`
identifies its `parent`, zero-based `binding` and `choice`. A choice has
`kind="factor"` or `kind="reverse"` with a zero-based `index` within
its group, or `kind="fiber"` with a canonical rational `value`. Siblings reconstruct all earlier choices
on their own cut grids. Each chart supplies a `witness`, its `claim`
and only the `splits` introduced in its new suffix. The queue and all
witness lists must end together. All charts, including the pending
continuations, consume the same budget.

A single local counterexample refutes the global comparison. Otherwise
a comparison established on a nonempty part can coexist with other
parts where the premises or the common domain are empty. If none are
established, report the missing common domain if any chart has that
outcome, then inconsistent premises. Each empty chart must itself pass
replay. For bounds, compare the checked algebraic endpoints exactly
across nonempty ranges and keep every tied chart. A bound is attained
if any of these charts attains it. No finite endpoint can beat an
unbounded side.

Each new coordinate is a partial rational function of the selected
parameter. Track every denominator and the intersection of operand
domains, including cancellation to zero. A missing value excludes that
parameter throughout the graph. Finally, evaluate the full original
system and retain exactly the cells on which all its rows hold.

Every original solution recovers the same coordinates by induction on
the definitions. Conversely every admitted parameter lifts to a solution
by the full-system check. This gives both inverse laws, even for an
isolated parameter or an empty locus. Exported numerator and denominator
coefficients are reconstructed during replay. They are valid only on
the reported projection domain.

[Section.lean](../formal/lean/Section.lean) proves projection, transport
of predicates, preservation of the range of a partial function and the
optimizer correspondence given a pair of inverse laws. It also constructs
the free axis, adjunction of a partial coordinate, restriction by an extra
predicate and the singleton and empty cases. The result assumes that evaluating
a substituted expression agrees with its value at the lifted point.

## Version 1 parametric real algebraic decomposition

`math_cert::real::parametric::verify_json` checks one-parameter real algebraic
decomposition, degenerate-case classification and quantifier coverage (`cells`,
`exists`, `forall`, `exists_unique`) over a rational predicate and premises in
`(parameter, variable)`. The envelope uses `math_cert::real::parametric::VERSION`
(version 1) and binds `mode`, `parameter`, `variable`, `quantifier`, the
original `predicate` program and all `assumptions`.

1. **Bivariate polynomial extraction**: replay compiles the caller's original
   `predicate` and every assumption in `Q[a][x]` without reducing rational
   fractions. All relation numerators, denominators, division holes, zero-power
   exclusions and `require` dependencies are interned into a deduplicated pool.
2. **Parameter-line completeness**: `witness.parameter_line` is verified with
   the existing univariate `Line::check` (square-free basis, disjoint rational
   and isolated irrational roots, exact global Sturm count).
3. **Collins–Bézout delineability**: replay checks an exact bijection between
   `witness.decompositions` and the extracted polynomial pool, verifying every
   identity `P(a,x) = c(a) * prod F_i(a,x)^{e_i}` in `Q[a][x]`, that the
   square-free parts of every content `c(a)` and every leading `x`-coefficient
   `lc_x(F_i)` divide `parameter_line.basis`, and that every self-Bézout
   (`deg_x(F_i) >= 2`, `U F_i + V dF_i/dx = R(a)`) and pairwise Bézout
   (`i < j`, `U F_i + V F_j = R(a)`) holds identically with `sqfree(R) | basis`.
   This guarantees constant degree, constant root multiplicity and zero root
   crossings on every open parameter interval, so one interior sample certifies
   the entire interval.
4. **Rational and algebraic fibers**: every open interval and rational critical
   point supplies a standard univariate `real::Witness`, replayed by exact
   substitution into the original `Program` and `table::evaluate`. Every
   irrational critical parameter `alpha in (lo, hi)` defined by square-free
   `M(a) = 0` supplies an `AlgebraicFiberWitness` (`cover` in `Q[a][x]` and
   disjoint rational points or sign-changing brackets). Replay uses dynamic
   evaluation modulo `M(a)` and `math-cert`'s Sylvester–Tarski sign oracle
   (zero root search) to verify square-freeness of `cover(alpha, x)`, exact
   divisibility `sqfree(P(alpha, x)) | cover(alpha, x)`, exact Sturm root count
   over `Q(alpha)`, and three-valued predicate signs on every fiber cell.
5. **Degeneracies and quantifiers**: on every critical parameter point replay
   independently detects `leading_coefficient_zero`, `polynomial_vanished`,
   `denominator_vanished` and `root_collision`. Pure-parameter assumptions
   (those not mentioning the target variable) restrict the parameter `domain`;
   assumptions mentioning the target variable restrict the quantified fiber at
   each parameter value (so an empty fiber yields `false` for `exists` /
   `exists_unique`, vacuous `true` for `forall`, and `absent` for `cells`).
   Replay aggregates admitted fiber cells for the requested quantifier
   (`cells`, `exists`, `forall`, `exists_unique`), and derives the global
   `Decision` (`decomposed`, `always_true`, `always_false`,
   `always_undefined`, `conditional`, `inconsistent_assumptions`) and first
   `counterexample_cell`.

Scope limits: one real parameter and one real target variable with rational
arithmetic and constant integer exponents; multi-parameter CAD and radical or
transcendental parameter expressions are outside this route.

## Formal assurance

Rust replay checks concrete claims. A Lean model proves the stated theorem
in its own definitions. Exporting a file, successfully checking that file
in Lean, and proving correspondence between the Rust implementation and
the model are separate achievements. Coverage of the model alone gives
no direct implementation proof. The first correspondence targets are exact
rational arithmetic, interval containment and polynomial evaluation.

## Existing v1 format

The standalone entry point is `math_cert_legacy::verify_certificate`. The envelope
has `version`, `claim` and `witness`. Version 1 binds problem, targets,
base set, domain restrictions, assumptions, conclusion and completeness.
Canonical rational values have coprime numerator and positive denominator.
The representation of zero is `0/1`. Polynomial vectors use ascending degree.
Tests under [math-cert-legacy](../crates/math-cert-legacy/tests) exercise accepted claims,
altered evidence and conformance with selected [Lean models](../formal/lean).

The following tables index historical obligations and their exact subclasses.
A row covers its specific witness language. A v4 trace with the same topic
name does not acquire a certificate automatically. The transfer aims to
compose smaller common primitives and retain only routes with distinct
mathematical hypotheses.

## Real covers in legacy traces

`RealOrder` supplies the partition witness. The verifier rebuilds both
operands in source order, checks the original domain, and replays the
partition in `math-cert`. It obtains intervals from maximal runs of
accepted cells, including individual points. A finite endpoint must
equal the rational cut or annihilate its defining polynomial strictly
inside the isolating interval. Conjugate roots cannot be exchanged.

A chart can merge adjacent gaps only when their orders and the order
at the intervening point all agree. A zero or hole may remain essential
to the chart even when the answer includes the whole line. Each cut
represents one distinct root on the square-free axis. The replay checks
its sign, membership and availability over the whole cell. A chart
also supplies an illustrative point in each displayed gap. The trace
verifier checks its position against both ends of the gap. These
points play no part in proving the order.

The logarithmic variant also carries intervals in an auxiliary
coordinate. The verifier derives the substitution from the source,
checks those intervals against the witness, and checks their full
preimage with the log argument and base restrictions. This lift
remains part of legacy verification. The checker certifies the real
cover in that coordinate. The proof of the substitution belongs to
the trace verifier.

A `LogLevel` lift handles a logarithm with a constant coefficient
and constant terms. The trace verifier recovers a positive exact
threshold `T` and the direction of comparison, including the effect
of a base below one. It reconstructs the comparison of `ln(A)` and
`ln(T)` before replay. Keeping `ln(A)` enforces `A > 0` even when
the unguarded comparison would allow zero or negative arguments.
Direct products and quotients retain each denominator and each
base restriction in the source program.

Direct `RealOrder` replay also applies to univariate real equations.
Selection accepts only cells with `Order::Zero` and rejects undefined
cells. Because a real-line partition certifies membership rather than
algebraic multiplicity, finite roots are emitted as closed point
intervals `[r, r]`, empty solution sets as `NoSolution` over the reals,
and mixed or restricted-domain sets as canonical `IntervalSet` unions.
`RootSet`, `Identity`, complex `NoSolution`, and extra domain guards
outside the original expression are rejected under `RealOrder`.

## Legacy route inventory

Source of truth: [`Obligation`](../crates/math-core/src/ast/obligation.rs).
Step evidence and nested detail are checked by
[`verify_step_full`](../crates/math-core/src/verify/obligations.rs);
[`verify`](../crates/math-core/src/verify/solution.rs) checks the chain,
targets, conclusion, alternatives, branch reports and confidence.

| Family | Current obligations |
|---|---|
| Identities and equations | `ExprIdentity`, `EqAddSub`, `EqScale`, `Substitution`, `RootIsolation`, `NoSolutionProof`, `IdentityProof` |
| Domains and order | `InequalityPreserved`, `ImplicationStep`, `ApplyInjective`, `DomainFilter`, `IntervalSignProof`, `RealOrder`, `ParametricCaseSplit` |
| Systems | `SystemEquivStep`, `SystemSubstitution`, `NonlinearSystemProof` |
| Trigonometry | `TrigIdentity`, `TrigEquationProof`, `TrigInequalityProof` |
| Calculus | `DerivativeCheck`, `DerivStep`, `ImplicitDerivCheck`, `GradientCheck`, `TaylorCheck`, `LimitCheck`, `LimitStep`, `IntegralStep`, `AntiderivativeCheck`, `AntiderivativeBackSubst`, `DefiniteIntegralCheck`, `FtcEvalBar`, `AreaCheck` |
| Differential equations | `OdeCheck`, `OdeStep`, `OdeSystemCheck`, `LaplaceCheck` |
| Linear algebra | `MatrixCheck`, `MatrixStep`, `MatrixDecompCheck` |
| Other exact and analytic routes | `ComplexIdentity`, `CombinatoricsCheck`, `NumberTheoryCheck`, `SumStep`, `SeriesCheck`, `ConicCheck`, `FunctionAnalysisCheck` |

## Conformance cases

| Claim and evidence | Required outcome |
|---|---|
| `(x+1)² = x²+2x+1`, coefficients `[1,2,1]` | Accept |
| `x−x = 0`, coefficients `[]` | Accept |
| Same identity, `[0]` | Reject noncanonical evidence |
| `(x+1)² = x²+2x+2`, coefficients `[1,2,1]` | Reject altered conclusion |
| Correct identity, coefficient `2/2` | Reject noncanonical rational |
| Correct proof for a different variable or stronger assumptions | Reject claim mismatch |
| `x²=1`, answer `{1}`, substitution only | Reject complete claim |
| `x/x=1`, answer all reals | Reject lost exclusion at zero |
| `ax=0`, only the branch `a≠0` | Reject missing branch |
| Missing witness, duplicate key or version `2` | Reject before replay |

## Existing route index

| Obligation family | `Obligation` variants | Historical route (`crates/math-cert-legacy`) | Lean 4 model (`formal/lean/`) | Completeness boundary | Lean exporter |
|---|---|---|---|---|---|
| Identities & equations | `ExprIdentity` | `PolyIdentityQ`, `RationalCancelQ`, `PolyDivQ` | `PolyIdentity`, `RationalCancelCert`, `PolyDivCert`, `PolyRemainderFactorCert` | `Complete` over `Q[x]`/`Q(x)` | Yes |
| Identities & equations | `EqAddSub`, `EqScale` | `EqStepQ` (`step_alg_q`) | `EqEquivCert` (`checkEqStep_equiv`) | `Complete` bidirectional step | Yes |
| Identities & equations | `RootIsolation` | `PolyRootSetQ`, `ClosedRatInterval::check_root_isolation_list` | `PolyRootCert`, `SturmRootCert`, `QuarticRationalRootCert` | `Complete` (split `Q`) / monotone boxes | Yes |
| Identities & equations | `NoSolutionProof`, `IdentityProof` | `PolyOutcomeQ` (`step_alg_q`) | `PolyOutcomeCert`, `PolyVietaCert` | `Complete` over `Q[x]` | Yes |
| Identities & equations | `Substitution` | `SubstCheckQ` (`step_ext_q`) | `SubstCert` | **`SoundOnly` strictly enforced** | Yes |
| Domains & order | `InequalityPreserved` | `IneqStepQ` (`step_alg_q`) | `IneqStepCert` (`checkIneqStep_equiv`) | `Complete` bidirectional step | Yes |
| Domains & order | `ImplicationStep` | `ImplicationStepQ` (`step_ext_q`) | `ImplicationCert` (`squaring_not_reversible`) | **`SoundOnly` strictly enforced** | Yes |
| Domains & order | `ApplyInjective` | `InjectiveStepQ` (`step_alg_q`) | `InjectiveCert` (`rat_cube_injective`) | `Complete` over `Q` | Yes |
| Domains & order | `DomainFilter` | `DomainFilterQ` (`step_alg_q`) | `DomainFilterCert`, `DomainLatticeCert` | `Complete` partition | Yes |
| Domains & order | `IntervalSignProof` | `PolySignIntervalQ` (`ineq_q`) | `PolyIneqCert`, `RatIntervalCert` | `Complete` split `Q[x]` | Yes |
| Domains & order | `ParametricCaseSplit` | `ParametricLinearQ` (`param_q`) | `ParametricLinearCert` | `Complete` covering partition | Yes |
| Systems | `SystemEquivStep` | `LinearSysStepQ` (`step_alg_q`) | `SystemEquivCert` | `Complete` invertible row ops | Yes |
| Systems | `SystemSubstitution` | `LinearSystemQ` (`linear_q`) | `LinearSystemCert`, `LinearSystemCramerCert` | `Complete` via `B * A = I` | Yes |
| Systems | `NonlinearSystemProof` | `NonlinearSystemQ` (`analysis_q`) | `NonlinearSystemCert` | `SoundOnly` nonempty tuple verification | Yes |
| Trigonometry | `TrigIdentity` | `TrigCircleQ` (`multivar_q`) | `TrigCircleCert`, `WeierstrassTrigCert`, `ChebyshevPolyCert`, `ComplexPolarExpCert` | `Complete` on rational unit circle | Yes |
| Trigonometry | `TrigEquationProof`, `TrigInequalityProof` | `TrigCosEqQ`, `TrigCosGeQ` (`step_ext_q`) | `TrigEqBoundCert` | `Complete` (empty/all) or `SoundOnly` (one point) | Yes |
| Calculus | `DerivativeCheck`, `DerivStep` | `PolyDerivQ`, `DerivStepQ` | `PolyDerivCert`, `DerivStepCert`, `LeibnizProductRuleCert` | `Complete` over `Q[x]` | Yes |
| Calculus | `ImplicitDerivCheck`, `GradientCheck` | `ImplicitDerivQ`, `GradPartialQ` | `ImplicitDerivCert`, `MultivarDerivCert` | `Complete` over `Q[x_1..x_m]` | Yes |
| Calculus | `TaylorCheck` | `TaylorPolyQ` (`calc_ext_q`) | `TaylorExpandCert`, `TaylorRemainderCert` | `Complete` over `Q[x]` | Yes |
| Calculus | `LimitCheck`, `LimitStep` | `RatLimitQ`, `LimitStepQ` | `RatLimitCert`, `LimitStepCert` | `Complete` over `Q(x)` | Yes |
| Calculus | `AntiderivativeCheck`, `DefiniteIntegralCheck` | `PolyIntegralQ` (`calc_q`) | `PolyIntegralCert`, `LagrangeInterpCert` | `Complete` over `Q[x]` | Yes |
| Calculus | `IntegralStep`, `AntiderivativeBackSubst` | `IntegralIbpQ`, `IntegralUSubstQ` | `IntegralStepCert`, `IntegrationPartsCert`, `PartialFractionCert` | `Complete` over `Q[x]` | Yes |
| Calculus | `FtcEvalBar`, `AreaCheck` | `FtcBarQ`, `PolyAreaSplitQ` | `FtcBarCert`, `AreaSplitCert` | `Complete` over `Q[x]` | Yes |
| Differential equations | `OdeCheck`, `OdeStep`, `OdeSystemCheck` | `OdePolyQ`, `OdeStepQ`, `OdeSystemQ` | `OdePolyCert`, `OdeStepCert`, `OdeSystemCert`, `LinearOdeSuperpositionCert` | `Complete` over `Q[t]` | Yes |
| Differential equations | `LaplaceCheck` | `LaplacePolyQ` (`calc_ext_q`) | `LaplaceCert` (`laplacePolyAux_injective`) | `Complete` over `Q[t]` | Yes |
| Linear algebra | `MatrixCheck`, `MatrixStep`, `MatrixDecompCheck` | `MatrixEigenQ`, `VectorAlgebraQ`, `MatrixRowStepQ`, `MatrixDecompQ` | `MatrixEigenCert`, `EigenTraceDetCert`, `VectorAlgebraCert`, `VectorCauchyCert`, `Vector3DGeometryCert`, `LinearIndependenceCert`, `MatrixRowStepCert`, `MatrixDecompCert`, `MatrixOrthogonalCert`, `Matrix3x3DetCert`, `Matrix3x3InverseCert` | `Complete` over `Q` | Yes |
| Other exact & analytic | `ComplexIdentity` | `ComplexArithQ` (`complex_q`) | `ComplexArithCert`, `ComplexRootsUnityCert`, `ComplexDeMoivreCert`, `DiscreteFourierParsevalCert` | `Complete` over `Q(i)` | Yes |
| Other exact & analytic | `CombinatoricsCheck`, `NumberTheoryCheck` | `CombinatoricsQ`, `NumberTheoryQ` (`discrete_q`) | `CombinatoricsCert`, `BinomialPascalCert`, `ProbabilityDiscreteCert`, `ModularArithCert`, `ModularCongruenceCert`, `ModularArithmeticRingCert`, `EuclidGcdBezoutCert`, `PellEquationCert`, `ContinuedFractionCert`, `ChineseRemainderCert` | `Complete` over `N`/`Z` | Yes |
| Other exact & analytic | `SumStep`, `SeriesCheck` | `FiniteSumQ`, `GeoSeriesQ` | `FiniteSumCert` (`discrete_ftc`), `RisingFactSumCert`, `GeoSeriesCert`, `RecurrenceFibCert`, `AlternatingSeriesCert`, `HarmonicOresmeCert` | `Complete` over `Q` | Yes |
| Other exact & analytic | `ConicCheck`, `FunctionAnalysisCheck` | `ConicCheckQ`, `FuncExtremaQ` | `ConicSectionCert`, `ConicFocusDirectrixCert`, `FuncAnalysisCert`, `QuadraticFormDefiniteCert` | `Complete` over `Q` | Yes |
| Cross-cutting laws | Radical/log, abs/exp, det2, means & interval TCB laws | `ClosedRatInterval` (`rat_interval.rs`), `#[cfg(kani)] kani_proofs.rs` | `DomainLatticeCert`, `RatIntervalCert`, `AlgRadLogCert`, `SturmRootCert`, `AbsExpIneqCert`, `Det2LawsCert`, `InequalityMeansCert`, `CauchySchwarzChebyshevCert`, `BernoulliPowerBoundCert` | Sound enclosure, order, det & domain laws | Lean model |
