# Local reasoning server

`rustmath-mcp` is the Model Context Protocol product. It uses standard
input and output. It does not open a network listener. Build from the
workspace with `cargo build --locked --release -p math-mcp` and configure
the client to launch the resulting `rustmath-mcp` executable without
arguments. When the binary is on the executable search path, clients that
use a command and argument list can use the following registration.

```json
{"command":"rustmath-mcp","args":[]}
```

The server implements [discovery](https://modelcontextprotocol.io/specification/2026-07-28/server/discover)
and [request metadata](https://modelcontextprotocol.io/specification/2026-07-28/basic/index)
for the 2026-07-28 revision. It also accepts
[initialization](https://modelcontextprotocol.io/specification/2025-11-25/basic/lifecycle)
for the 2025-11-25 and 2025-06-18 revisions. See the protocol specifications
for [stdio framing](https://modelcontextprotocol.io/specification/2026-07-28/basic/transports/stdio)
and [tools](https://modelcontextprotocol.io/specification/2026-07-28/server/tools).

## Explicit HTTP transport

Build the optional executable with
`cargo build --locked --release -p math-mcp --features streamable-http --bin rustmath-mcp-http`.
Launch `rustmath-mcp-http` separately. Supply a freshly generated secret in
`RUSTMATH_HTTP_TOKEN` through a private environment. Use 32–256 characters
from the ASCII letters, digits and `-._~+/=`. Pass the same secret to the
client as a bearer token. Keep it out of arguments, URLs and logs.

The executable listens on IPv4 loopback only. By default the operating
system selects the port. Set `RUSTMATH_HTTP_PORT` for a fixed port.
Standard error prints the endpoint `http://127.0.0.1:<port>/rustmath`.
Stop the process to discard all state. One process serves one owner.
All clients holding its token share the same session store, active request
IDs and limits. Use separate processes for separate owners. There is no
TLS, remote access configuration, OAuth or browser client support.

Send one JSON-RPC message per POST with `Content-Type: application/json`
and `Accept: application/json, text/event-stream`. Host must name
`127.0.0.1` or `localhost` and the bound port. When present, Origin must
match the local HTTP origin. The service uses the single JSON response
option of [Streamable HTTP](https://modelcontextprotocol.io/specification/2026-07-28/basic/transports/streamable-http).
Notifications receive an empty 202 response. GET and DELETE return 405.
There is no event stream or transport session. Use the explicit math
session handles across calls.

For the current revision, mirror the request metadata in
`MCP-Protocol-Version`, the method in `Mcp-Method` and the tool name in
`Mcp-Name` on tool calls. Conflicting headers fail before dispatch.
[Earlier clients](https://modelcontextprotocol.io/specification/2025-11-25/basic/transports)
may initialize and send their negotiated version on subsequent POSTs.
HTTP requests share one worker and a queue of 16 frames. Limits include
24 connections, a 1 MiB request, five seconds each for headers and body,
eight seconds for queuing and calculation and 16 seconds total per
connection. Cancellation observed before publication discards staged
changes. A lost response alone cannot establish that a write was rolled
back. Check the session revision before retrying.

## Calls

Start with `capabilities` for examples and live limits. Each formula is a
[LaTeX math body](LATEX.md). Escape backslashes once when writing JSON.
The following examples show the parameters of `tools/call`, excluding
any required protocol metadata.

```json
{
  "name": "verify_step",
  "arguments": {
    "left": "x^2=x", "right": "x=1", "goal": "solutions",
    "reason": {"rule": "divide", "divisor": "x"}
  }
}
```

The step loses zero. Both the proposition and the stated reason fail.
For a forward candidate step, verify the remaining direction before
accepting the answer.

```json
{
  "name": "verify_chain",
  "arguments": {
    "start": "\\sqrt{x+2}=x",
    "steps": [
      {"kind":"step","from":0,"to":"x+2=x^2","goal":"implies","reason":{"rule":"square"}},
      {"kind":"filter","from":1,"to":"x=2"}
    ]
  }
}
```

| Tool | Purpose |
| --- | --- |
| `parse` | Inspect the interpretation, canonical LaTeX and names in a formula |
| `evaluate` | With `at`, check a rational function at an exact real argument. Otherwise expand definitions and return a scalar, a checked predicate, a sign analysis, list items or a symbolic preview |
| `check_equivalence`, `find_counterexample` | Check `strict`, `common`, `solutions` or `implies` and report an exact witness on failure |
| `verify_step` | Assess a proposition and its optional reason separately |
| `verify_chain` | Verify a proof graph, case coverage, filters and final answer |
| `solve` | Compute all true points of a real predicate, or solve an affine system with `variables` |
| `parametric` | Decompose a one-parameter rational predicate into parameter cells, degeneracies and quantifier regions (`cells`, `exists`, `forall`, `exists_unique`) |
| `analyze` | Check signs, rational function variation or sharp global bounds on a restricted domain |
| `differentiate` | Compute or verify the derivative of a rational function with its original domain |
| `simplify`, `transform` | Generate or check a rational rewrite with domain restrictions |
| `verify_certificate` | Independently replay the supplied certificate against a separately specified question |
| `export_lean` | Generate a standalone Lean 4 theorem for a replayed claim |
| `session` | Manage explicit, process-local contexts |

See the [native API](RUST_API.md) for proof semantics. Supply
`interpretation` (school or programmable), a LaTeX `variable` and
`assumptions` as needed. For a certificate pass `goal`, `left`, optional
`right` and `certificate`. Supply the original context.

For `differentiate`, pass `expression` alone to generate a derivative.
To check proposed work add `candidate` and optional `guards`. Asking for
`detail` equal to `proof` returns independent `domain_check` and
`value_check` evidence when a value can be certified. Supply the guards
as additional assumptions only for replay of the value check, after
verifying the domain check against the original premises.

```json
{
  "name": "differentiate",
  "arguments": {
    "expression": "\\frac{x^3}{x}", "candidate": "2x", "guards": ["x\\ne0"]
  }
}
```

## Lean proof candidates

```json
{"name":"export_lean","arguments":{"left":"x^2-5x+6=0","goal":"solve"}}
```

Provide the same fields as `verify_certificate` to export previously
obtained evidence. If `certificate` is absent a new search and independent
replay precede export. `verification` gives the Rust verdict. A response
with `status` equal to `generated` always has `lean_checked` equal to
false. Pass `artifact.source` to Lean independently and examine the
[theorem, scope and axioms](CERTIFICATES.md). The server never executes
supplied Lean code or launches an external prover.

## Programs

Open a programmable session. Supply the returned handle as `session`
in subsequent requests. The following three lines are separate tool calls.

```jsonl
{"name":"session","arguments":{"action":"open","interpretation":"programmable"}}
{"name":"session","arguments":{"action":"define","session":"HANDLE","signature":"f(t)","body":"t^2+1","timing":"captured","if_revision":0}}
{"name":"evaluate","arguments":{"session":"HANDLE","expression":"f(3)","if_revision":1}}
```

`define` installs or replaces a definition. The default `captured` timing
fixes its global bindings. Choose `delayed` to consult the current snapshot
at invocation. See [program examples](LATEX.md). Each change to an existing
session, including restore, advances its `revision`. An optional `if_revision`
checks that handle before executing a request. Forked handles then evolve
independently. The value 10 in this example is available at `result.value`.

To retain a symbolic derivative in the same session, define `g(x)` with
body `\operatorname{diff}(f(x),x)`. For the example above `g(3)` evaluates
to 6. The operator binds a formal variable before applying the argument.
Negative powers, poles and cancelled factors still restrict its domain.
Request `differentiate` separately to certify the derivative itself.

For `replace`, `expansion.rewrites` counts distinct structural matches.
The server marks executed rules as `not_checked`. To prove an edit, call
`transform` with the original input, proposed output and any necessary
guards, and examine its independent domain and equality obligations.

The `expansion` object reports `certified` as false. Execution, including
the choice of an arm in a conditional, is outside the proof boundary.
The mathematical status belongs to the expanded claim. In the example the
checked equality is between `3^2+1` and `10`. A list reports the intersection
policy for element domains. A symbolic result claims no proof. Function
previews can depend on captured environments that cannot be copied as text.

Use `solve`, `verify_step`, `differentiate` and other mathematical tools
directly with the active session. `verify_certificate` takes the expanded
claim and premises. It never interprets the program again. A receipt for an
expanded claim does not prove that the original source expands to that claim.

## Reading responses

Tool results contain structured data and the same JSON as text.
A counterexample is a successful computation. The checked proposition
has status `disproved`. Check `accepted` before trusting a step or graph.
An invalid derivation can end in a correct answer. Inspect `claim_status`
and `reason_status` for steps, then `first_issue` and `endpoint` for chains.
Numbers in display formulas and counterexamples are exact.

`detail` selects `minimal`, `standard` (default), `detailed` or `proof`.
`include` can request `cells`, `solution_points`, `certificate`, `steps`,
`obligations`, `usage` or a whole `derivation`. Proof output normally
includes individual [certificates](CERTIFICATES.md) for checked comparisons.
A certificate for the endpoint alone cannot establish intermediate steps.

## Replaying a whole derivation

Request `include: ["derivation"]` with `verify_step`, `verify_chain`,
`simplify`, `transform` or `differentiate`.
The response contains one `replay` object for the submission. A verified
replacement step or corrected chain has a separate
`repair.verification.replay`. For example, submit the following comparison.

```json
{
  "name": "verify_step",
  "arguments": {
    "left": "x^2=0", "right": "x=0", "goal": "solutions",
    "reason": {"rule":"divide","divisor":"x"},
    "review": "repair", "include": ["derivation"]
  }
}
```

The solution sets agree. The named division is invalid at zero.
Compare `replay.claim` with the expected expanded input, including
the declared reasons, premises, coordinate order and any system.
Call `verify_certificate` with all fields of that claim and the separate
`certificate` field from the same package. Use a fresh call without a
session handle. For `goal="derivation"` the inputs are in `submission`.
The replay returns `certificate_valid=true` and `accepted=false` in this
example. The checked replacement reason yields `accepted=true` in its own
replay. A malformed or mismatched proof is a tool error.

For a transformation the submission has `kind="rewrite"` and contains
the expanded source, candidate, goal and all guards. A certificate can
establish a failed domain comparison by itself. A usable value requires
a second check of equality or the derivative. The field `accepted` is
false whenever the value is absent. Keep `guards` with any usable value.

With `derivation` selected, even `detail="proof"` omits the separate
leaf certificates unless `include` also lists `certificate`. Large graphs
can exceed the input limit for a subsequent call. In that case the result
retains its verdict and reports `replay_omitted="size_limit"`. Recheck
the original graph directly or request individual proofs. See the
[proof boundary](CERTIFICATES.md#whole-derivation-replay).

## Context and resource ownership

Calls without handles are independent. `session` accepts `action`.
Use `open` and retain the returned `session` handle. `assume` adds
premises to that context. Assumptions on a mathematical call apply only
to that call. `snapshot` returns an immutable `snapshot` handle. `fork`
copies either kind of handle. `restore` takes a target session and a
snapshot of the same family. `inspect` and `close` take one handle.
Restarting the process discards all contexts.

Each invocation can lower `timeout_ms` and `operations`. A session, its
snapshots and its forks share a work budget. The stdio reader limits
frames to 1 MiB and string IDs to 256 UTF-8 bytes. At most 65,536 opening
brackets, opening braces, commas and colons outside strings are allowed
per frame. The queue holds at most 16 raw frames. Responses are limited
to 4 MiB including the text copy. Select a smaller detail level for large
derivations.

A single worker processes requests in order. The reader accepts cancellation
during computation, including when the queue is full. A pending session
change commits only after successful bounded encoding and an atomic check
for cancellation. A cancelled or failed computation still consumes its call
and actual work. Cancelling a queued request before execution costs no work.


## Function analysis

```json
{"name":"analyze","arguments":{"expression":"x+1/x","assumptions":["x>0"],"goal":"analysis","detail":"proof"}}
```

The result has a pole at zero, a right limit of positive infinity,
a decreasing interval `(0,1]` and an increasing interval `[1,∞)`.
The only strict local minimum is at 1. Extrema fields contain input
points, so use `evaluate` for the corresponding function values.

`goal="analysis"` requires a rational function. `goal="sign"` asks only for
domain, zeros and signs, including [rational powers](RUST_API.md#rational-powers)
and [arithmetic with square roots](RUST_API.md#arithmetic-with-square-roots).
Omitting
the goal selects rational analysis where available and otherwise tries
signs for unsupported operations. Inspect `claim.goal` before using
any conclusion. Replay an analysis via `verify_certificate` with the
returned claim fields and its certificate.

The proof covers the original domain, the joint sign table and the
reduced rational extension. The [native projection](RUST_API.md#rational-function-analysis)
derives intervals, asymptotes and local extrema. `include=["cells"]`
exposes the table, boundary points and extension. Fields prefixed by
`intrinsic_` describe the input before imposing caller assumptions.
One missing side of a vertical asymptote means the admitted domain
cannot approach the pole from that side.

## Global bounds

```json
{"name":"analyze","arguments":{"expression":"x+1/x","assumptions":["x>0","x\\ne 1"],"goal":"bounds","detail":"proof"}}
```

The result has a finite `infimum` of 2 with `attained=false`, an empty
`optimizers` set and an unbounded `supremum`. Removing the second assumption
makes the lower bound a minimum at 1. Each finite bound has a readable
`value` and a reusable `exact` LaTeX argument for `evaluate`. The result
`kind="empty"` has neither bound. Always check `status` first. The proof
covers [both bounds and attainment](CERTIFICATES.md#version-3-global-bounds).
Pass the fields of `claim` with `certificate` to `verify_certificate`.

## Exact substitution

Use `include=["solution_points"]` on a scalar `solve` call. For a certified
finite set this returns an ordered array of exact LaTeX descriptors.
`[]` means the empty set and `null` means infinitely many solutions.
Detailed and proof responses include this field automatically.

```json
{"name":"solve","arguments":{"expression":"x^2=2\\land x>0","include":["solution_points"]}}
{"name":"evaluate","arguments":{"expression":"1/(x-3)","at":"\\sqrt{2}","detail":"proof"}}
```

An agent can copy any element of `solution_points` into `at`. A rational
expression in one variable may be evaluated at a rational, a signed square
root of a nonnegative rational or a selected algebraic root. Here `t` is
local to the point, even when the surrounding session defines `t`.

```json
{"name":"evaluate","arguments":{"expression":"x^3","at":"\\operatorname{Root}(t^3-2,(1,2))"}}
```

Check `kind`. Only `value` carries a number in `value` and a reusable
descriptor in `exact`. An excluded point yields `outside_assumptions`.
An admitted hole or pole yields `undefined`. The point certificate
covers the reported outcome at the supplied argument. To prove membership
in a solution set keep the separate `solve` certificate.

Supply `verify_certificate` with the fields of the reviewed `claim`,
including `goal="value"` and the unchanged `at`, and add `certificate`.
Check the returned value or exclusion against the one you need.
Saving only the human-readable radical may lose the original isolator.

## Linear systems

The `variables` field selects rectangular affine solving. Each entry
is one LaTeX symbol in column order. Give a single equation, a system in
`cases` or an augmented matrix with exactly one extra column on the right.

```json
{"expression":"\\begin{cases}2x+y=3\\\\4x+2y=6\\end{cases}","variables":["x","y"],"detail":"proof"}
```

For these `solve` arguments the solution is `x=(3-y)/2` for every real `y`.
The structured `space` contains `kind="affine"`, the point
`origin=["\\frac{3}{2}","0"]`, `free_indices=[1]` and one direction
`["-\\frac{1}{2}","1"]`. Free indices are zero-based. An empty directions
array describes a point. `kind="empty"` reports a checked contradiction.

To repeat a check, confirm the expanded `claim` against the intended
question. Pass its fields and the `certificate` object as arguments of
`verify_certificate`. The ordered `variables` are part of the proof.
Omit `variable`, `right` and `assumptions`. All entries use total affine
arithmetic over rational constants. A proof response must also fit a
subsequent replay input. Use the native batch profile for larger systems.

## Questions on a section

Supply `section` and `variables` together to `solve`, `analyze`,
`check_equivalence`, `find_counterexample`, `verify_step`, `verify_chain`
or `transform`. Use an affine system
with at most one free coordinate, a system covered by rational graphs
or a polynomial system in two variables with a finite complex intersection.
Keep the question or derivation in the usual fields for that tool. Extra `assumptions`
constrain that question. Omit `variable` and `at`. For `analyze`
choose `sign` (the default on a section) or `bounds`.

```json
{"expression":"xy","section":"x+y=1","variables":["x","y"],"assumptions":["x\\ge0","y\\ge0","x\\ne y"],"goal":"bounds","detail":"proof"}
```

For these `analyze` arguments, `coordinate="y"` indexes the reported
sets and `space` maps them back to the full plane. The minimum of zero
occurs at both `["1","0"]` and `["0","1"]`. The supremum is `1/4`
and `attained=false` because the midpoint is excluded.

For a graph, use a single equality or `cases`. A row can give a direct
assignment or be linear in one remaining coordinate. Several rows can
jointly determine that coordinate. For example, `xy=x` together with
`(x-1)y=x-1` gives `y=1` even at `x=0` and `x=1`. Either row alone leaves
a whole line of other solutions and cannot justify that assignment.

```json
{"expression":"z=3","section":"\\begin{cases}y=x^2\\\\z=(y^2-1)/(y-1)\\end{cases}","variables":["x","y","z"],"detail":"proof"}
```

This `solve` call has two solutions with `x=±√2`, `y=2` and `z=3`.
`space.kind="graph"` gives the ordered `definitions` for lifting the
displayed coordinate. Use `projection_domain` as well. Here it excludes
`x=±1`. Additional equations can also restrict this set. The
`admissible_domain` applies any extra premises before the question.
The question itself may have a smaller domain.

For a finite intersection of two-variable polynomial equations,
`space.kind="plane"` gives a separating linear coordinate and two
definitions. The `coordinate` field can be a new name. Read
`projection_domain` and all other sets in that coordinate.

```json
{"expression":"xy>0","section":"\\begin{cases}x^2+y^2=2\\\\x^2+2y^2=3\\end{cases}","variables":["x","y"],"detail":"proof"}
```

This `solve` example uses `space.projection="t=x+2y"`. The four
points of the system have distinct parameters `−3,−1,1,3`. The answer
contains `["-1","-1"]` and `["1","1"]` in `solution_points`.
Use `expression="x=x"` to select all four points.

`detailed`, `proof` or `include=["solution_points"]` requests full
vectors for solutions or for `minimizer_points` and `maximizer_points`.
An empty array means no such points, `null` means infinitely many.
A counterexample always includes its original `coordinates`. To replay,
pass the expanded `claim` fields with `certificate` to `verify_certificate`.
The checker binds both the original system and the separate question.

A system may also determine a final group of coordinates together.
For this `solve` request the equations give `x=y=1/(t+1)` away from
`t=±1`. The singular line at `t=1` supplies a second solution.

```json
{"expression":"x=1","section":"\\begin{cases}t x+y=1\\\\x+t y=1\\end{cases}","variables":["t","x","y"],"detail":"proof"}
```

Read `solution_points` for the two vectors `["0","1","1"]` and
`["1","1","0"]`. Replay checks the simultaneous elimination, the
singular line and the original equations.

### Multiple charts

```json
{"expression":"x^2+y^2","section":"xy=x","variables":["x","y"],"assumptions":["y\\ge1"],"goal":"bounds","detail":"proof"}
```

Here `analyze` returns `charts`. Chart 0 uses `x` and omits zero.
Chart 1 uses `y` on the line `x=0`. Read `space`, `coordinate`, all
projected sets and requested `cells` inside each chart. Chart indices
start at zero. The top-level status covers the entire original question.
A counterexample names its `chart` and full `coordinates`. A missing
common domain on just one chart does not rule out a comparison elsewhere.

Here the global `infimum` has `exact="1"`, `charts=[0,1]` and
`attaining_charts=[1]`. Only `["0","1"]` attains it. The supremum is
unbounded. The top-level vectors collect all contributing charts. A
finite list follows chart order and increasing local coordinate within
each chart. Preserve the entire `certificate`, including `branches`, for
replay. A missing branch invalidates the proof.

A polynomial can split into several graphs on the **same** coordinate.
For instance, this `solve` call returns `(-1,1)` and `(1,1)` from the
two ordinary lines and `(0,1)` from the vertical line.

```json
{"expression":"y=1","section":"x y^2=x^3","variables":["x","y"],"detail":"proof"}
```

Read all charts, even those with the same `coordinate`. The server
assigns an intersection to one chart only. In the proof each `splits`
entry describes the whole product for a new binding. A branch choice
identifies a direct factor, a reverse factor or a free fiber. Keep every empty
chart in the proof. Its emptiness can be essential to coverage.

A reverse factor changes the coordinate. The following `solve` call has
one chart with `y=x²` and one with `x=y²`.

```json
{"expression":"x=y","section":"(y-x^2)(x-y^2)=0","variables":["x","y"],"detail":"proof"}
```

Both `(0,0)` and `(1,1)` appear exactly once. The second chart excludes
the crossings assigned to the first. Its `choice` names an index in
`reverse`, separate from the direct `factors` list. Original holes
continue to restrict both charts.

## Parametric decomposition and quantifiers

Call `parametric` with `expression`, `parameter`, `variable` and optional
`quantifier` (`cells`, `exists`, `forall` or `exists_unique`, defaulting to
`cells`). Assumptions can constrain the parameter, the target variable or both.

```json
{
  "name": "parametric",
  "arguments": {
    "expression": "x^2 + a x + \\frac{1}{2} = 0",
    "parameter": "a",
    "variable": "x",
    "quantifier": "exists_unique",
    "detail": "proof"
  }
}
```

The response reports `decision`, `domain`, `true_region`, `false_region`,
`undefined_region`, an optional exact `counterexample`, and explicit `cells`
with fiber counts and structural `degeneracies` (`leading_coefficient_zero`,
`polynomial_vanished`, `denominator_vanished`, `root_collision`). Include
`cells` in `include` to also receive the raw `points` array on the parameter
line. To replay independently, pass the returned `claim` fields (`goal="parametric"`,
`parameter`, `variable`, `quantifier`, `left`, `interpretation` and any
`assumptions`) together with `certificate` to `verify_certificate`.

## Reviewing mistakes

For `verify_step` and `verify_chain`, `review` accepts `validate` (default),
`diagnose` and `repair`. The top-level verdict always concerns the original
submission. Diagnosis reports an issue, the failing node when applicable,
and a witness when available. Repair returns a separate proposal only on
failure. A proposal with `status` equal to `certified` includes its own
`verification`. A missing verified correction is `no_verified_repair`.

```json
{
  "name": "verify_step",
  "arguments": {
    "left": "x\\cdot(x-1)=0", "right": "x=1",
    "goal": "solutions", "review": "repair"
  }
}
```

Here the original still fails at zero. A corrected right side restores
the missing solution with a disjunction. For a guarded scalar replacement
use the returned `value` and `guards` together. For a corrected chain pass
`repair.chain` to `verify_chain` in the same context. See the [native
review contract](RUST_API.md#diagnose-a-submission-and-request-a-correction)
for the scope of each edit.

### Checking branch coverage on a system

```json
{
  "name": "verify_chain",
  "arguments": {
    "start": "x+y=1", "section": "xy=0", "variables": ["x","y"],
    "answer": "x=1\\lor y=1",
    "steps": [{"kind":"step","from":0,"when":"x=1","to":"y=0"}],
    "review": "repair", "detail": "proof"
  }
}
```

The endpoint is correct. The proposed branch covers only `(1,0)`.
The parent coverage check fails at `(0,1)` and the diagnosis reports
`witness.chart`, `witness.variables` and `witness.coordinates`. The chart
parameter alone may describe different points on different components.
The proposed extra case has a new coverage check, assembly and endpoint.
For each separate mathematical check, pass its own `claim` fields and
`certificate` together to `verify_certificate`. Keep the local assumptions
from that check when replaying it.

`transform` accepts the same `section` and `variables`. For example, on
`xy=0` the rewrite `x/x` to `1` needs `guards: ["x\\ne0"]`. Replacing
the guard by `x>0` discards part of the domain. Inspect `domain_check`
and `value_check` separately. Each chart has its own parameter domain.
