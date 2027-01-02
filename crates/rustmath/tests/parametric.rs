//! Integration tests for one-parameter real algebraic decomposition,
//! degenerate critical cells, irrational algebraic cuts, and quantifiers.

use rustmath::{
    Budget, Degeneracy, Error, Limits, ParametricCellView, ParametricDecision, Quantifier, Result,
    Session, State, Status,
};

fn run(
    session: &Session,
    pred: &str,
    param: &str,
    var: &str,
    q: Quantifier,
) -> Result<rustmath::CheckedParametric> {
    let mut b = Budget::new(Limits::INTERACTIVE);
    let checked = session.decompose_parameter(pred, param, var, q, &mut b)?;
    let json = checked.export(&mut b)?;
    let replayed = session.verify_parametric_certificate(pred, param, var, q, &json, &mut b)?;
    assert_eq!(replayed.conclusion(), checked.conclusion());
    assert_eq!(replayed.statement(), checked.statement());
    Ok(checked)
}

fn find_cell<'a>(cells: &'a [ParametricCellView], region: &str) -> Result<&'a ParametricCellView> {
    cells
        .iter()
        .find(|cell| cell.region == region)
        .ok_or(Error::Invariant("missing expected parameter cell"))
}

#[test]
fn linear_degree_drop_and_vanishing_identity() -> Result<()> {
    let s = Session::default();

    let exists = run(&s, "a x = 1", "a", "x", Quantifier::Exists)?;
    let c = exists.conclusion();
    assert_eq!(c.status, Status::Certified);
    assert_eq!(c.decision, ParametricDecision::Conditional);
    assert_eq!(c.domain, r"\mathbb{R}");
    assert_eq!(c.true_region, r"(-\infty,0) \cup (0,\infty)");
    assert_eq!(c.false_region, r"\{0\}");
    assert_eq!(c.undefined_region, r"\varnothing");
    assert_eq!(c.counterexample.as_deref(), Some("0"));
    assert_eq!(c.cells.len(), 3);
    assert_eq!(c.cells[1].region, r"\{0\}");
    assert!(
        c.cells[1]
            .degeneracies
            .contains(&Degeneracy::LeadingCoefficientZero)
    );

    let uniq = run(&s, "a x = a^2 - a", "a", "x", Quantifier::ExistsUnique)?;
    let cu = uniq.conclusion();
    assert_eq!(cu.decision, ParametricDecision::Conditional);
    assert_eq!(cu.true_region, r"(-\infty,0) \cup (0,\infty)");
    assert_eq!(cu.false_region, r"\{0\}");
    assert_eq!(cu.counterexample.as_deref(), Some("0"));
    let zero_cell = find_cell(&cu.cells, r"\{0\}")?;
    assert!(
        zero_cell
            .degeneracies
            .contains(&Degeneracy::LeadingCoefficientZero)
    );
    assert!(
        zero_cell
            .degeneracies
            .contains(&Degeneracy::PolynomialVanished)
    );
    assert_eq!(zero_cell.fiber.true_intervals, 1);
    Ok(())
}

#[test]
fn quadratic_degree_drop_discriminant_and_inequality() -> Result<()> {
    let s = Session::default();

    let pred = "(a - 1) x^2 + 2 a x + a + 3 = 0";
    let ex = run(&s, pred, "a", "x", Quantifier::Exists)?;
    assert_eq!(ex.conclusion().true_region, r"(-\infty,\frac{3}{2}]");
    assert_eq!(ex.conclusion().false_region, r"(\frac{3}{2},\infty)");

    let uq = run(&s, pred, "a", "x", Quantifier::ExistsUnique)?;
    assert_eq!(uq.conclusion().true_region, r"\{1,\frac{3}{2}\}");
    let drop_cell = find_cell(&uq.conclusion().cells, r"\{1\}")?;
    assert!(
        drop_cell
            .degeneracies
            .contains(&Degeneracy::LeadingCoefficientZero)
    );
    let disc_cell = find_cell(&uq.conclusion().cells, r"\{\frac{3}{2}\}")?;
    assert!(disc_cell.degeneracies.contains(&Degeneracy::RootCollision));

    let ineq = r"a x^2 - (a + 1) x + 1 \le 0";
    let ex_i = run(&s, ineq, "a", "x", Quantifier::Exists)?;
    assert_eq!(ex_i.conclusion().decision, ParametricDecision::AlwaysTrue);
    assert_eq!(ex_i.conclusion().true_region, r"\mathbb{R}");
    assert_eq!(ex_i.conclusion().counterexample, None);

    let fa_i = run(&s, ineq, "a", "x", Quantifier::Forall)?;
    assert_eq!(fa_i.conclusion().decision, ParametricDecision::AlwaysFalse);
    assert_eq!(fa_i.conclusion().true_region, r"\varnothing");

    let uq_i = run(&s, ineq, "a", "x", Quantifier::ExistsUnique)?;
    assert_eq!(uq_i.conclusion().true_region, r"\{1\}");
    assert_eq!(uq_i.conclusion().cells.len(), 5);
    Ok(())
}

#[test]
fn irrational_quadratic_and_cubic_parameter_cuts() -> Result<()> {
    let s = Session::default();

    let eq = r"x^2 + a x + \frac{1}{2} = 0";
    let ex = run(&s, eq, "a", "x", Quantifier::Exists)?;
    assert_eq!(
        ex.conclusion().true_region,
        r"(-\infty,-\sqrt{2}] \cup [\sqrt{2},\infty)"
    );
    assert_eq!(ex.conclusion().false_region, r"(-\sqrt{2},\sqrt{2})");

    let uq = run(&s, eq, "a", "x", Quantifier::ExistsUnique)?;
    assert_eq!(uq.conclusion().true_region, r"\{-\sqrt{2},\sqrt{2}\}");
    for region in [r"\{-\sqrt{2}\}", r"\{\sqrt{2}\}"] {
        let cell = find_cell(&uq.conclusion().cells, region)?;
        assert!(cell.degeneracies.contains(&Degeneracy::RootCollision));
        assert_eq!(cell.fiber.true_points, 1);
        assert_eq!(cell.fiber.true_intervals, 0);
    }

    let fa = run(
        &s,
        r"x^2 + a x + \frac{1}{2} > 0",
        "a",
        "x",
        Quantifier::Forall,
    )?;
    assert_eq!(fa.conclusion().true_region, r"(-\sqrt{2},\sqrt{2})");

    let uq_c = run(&s, "x^2 - a^3 + 2 = 0", "a", "x", Quantifier::ExistsUnique)?;
    assert_eq!(uq_c.conclusion().cells.len(), 3);
    assert_eq!(uq_c.conclusion().cells[0].quantified, State::False);
    assert_eq!(uq_c.conclusion().cells[1].quantified, State::True);
    assert_eq!(uq_c.conclusion().cells[2].quantified, State::False);
    assert!(
        uq_c.conclusion().cells[1]
            .degeneracies
            .contains(&Degeneracy::RootCollision)
    );

    let uq_cx = run(
        &s,
        "x^2 + a x + a^3 - 1 = 0",
        "a",
        "x",
        Quantifier::ExistsUnique,
    )?;
    assert_eq!(uq_cx.conclusion().cells.len(), 3);
    assert_eq!(uq_cx.conclusion().cells[1].quantified, State::True);
    assert_eq!(uq_cx.conclusion().cells[1].fiber.true_points, 1);
    Ok(())
}

#[test]
fn rational_poles_removable_holes_and_zero_powers() -> Result<()> {
    let s = Session::default();

    let rat = r"\frac{x - a}{x - 1} \ge 0";
    let fa_unrestricted = run(&s, rat, "a", "x", Quantifier::Forall)?;
    assert_eq!(fa_unrestricted.conclusion().true_region, r"\varnothing");
    assert_eq!(fa_unrestricted.conclusion().undefined_region, r"\{1\}");
    let cell_one = find_cell(&fa_unrestricted.conclusion().cells, r"\{1\}")?;
    assert!(cell_one.degeneracies.contains(&Degeneracy::RootCollision));

    let mut b = Budget::new(Limits::INTERACTIVE);
    let punctured = s.assuming(r"x \ne 1", &mut b)?;
    let fa_punctured = run(&punctured, rat, "a", "x", Quantifier::Forall)?;
    assert_eq!(fa_punctured.conclusion().true_region, r"\{1\}");

    let ex_van = run(&s, r"\frac{1}{a x} > 0", "a", "x", Quantifier::Exists)?;
    assert_eq!(
        ex_van.conclusion().true_region,
        r"(-\infty,0) \cup (0,\infty)"
    );
    assert_eq!(ex_van.conclusion().undefined_region, r"\{0\}");
    let cell_zero = find_cell(&ex_van.conclusion().cells, r"\{0\}")?;
    assert!(
        cell_zero
            .degeneracies
            .contains(&Degeneracy::DenominatorVanished)
    );

    let fa_zp = run(&s, "(x - a)^0 = 1", "a", "x", Quantifier::Forall)?;
    assert_eq!(
        fa_zp.conclusion().decision,
        ParametricDecision::AlwaysUndefined
    );
    assert_eq!(fa_zp.conclusion().true_region, r"\varnothing");
    assert_eq!(fa_zp.conclusion().undefined_region, r"\mathbb{R}");
    Ok(())
}

#[test]
fn irrational_vanishing_denominator_and_multifactor_collisions() -> Result<()> {
    let s = Session::default();

    let ex_id = run(
        &s,
        r"\frac{x - a}{a^2 - 2} > 0",
        "a",
        "x",
        Quantifier::Exists,
    )?;
    assert_eq!(
        ex_id.conclusion().undefined_region,
        r"\{-\sqrt{2},\sqrt{2}\}"
    );
    assert_eq!(
        ex_id.conclusion().true_region,
        r"(-\infty,-\sqrt{2}) \cup (-\sqrt{2},\sqrt{2}) \cup (\sqrt{2},\infty)"
    );
    for region in [r"\{-\sqrt{2}\}", r"\{\sqrt{2}\}"] {
        let cell = find_cell(&ex_id.conclusion().cells, region)?;
        assert!(cell.degeneracies.contains(&Degeneracy::DenominatorVanished));
    }

    let uq_m = run(
        &s,
        "(x^2 - a)(x^2 - a^2 + 2) = 0",
        "a",
        "x",
        Quantifier::ExistsUnique,
    )?;
    assert_eq!(uq_m.conclusion().true_region, r"\{-\sqrt{2},0\}");
    let cell_sqrt2 = find_cell(&uq_m.conclusion().cells, r"\{\sqrt{2}\}")?;
    assert_eq!(cell_sqrt2.fiber.true_points, 3);
    let cell_two = find_cell(&uq_m.conclusion().cells, r"\{2\}")?;
    assert!(cell_two.degeneracies.contains(&Degeneracy::RootCollision));
    assert_eq!(cell_two.fiber.true_points, 2);

    // Adjacent irrational roots on an algebraic fiber (`x = +-2^(1/4)` at `a = sqrt(2)`).
    let mut b = Budget::new(Limits::INTERACTIVE);
    let sqrt2_ctx = s.assuming("a^2 = 2", &mut b)?;
    let adj = run(&sqrt2_ctx, "x^2 - a = 0", "a", "x", Quantifier::Exists)?;
    assert_eq!(adj.conclusion().true_region, r"\{\sqrt{2}\}");
    assert_eq!(adj.conclusion().false_region, r"\{-\sqrt{2}\}");

    // Constant-multiplicity factor `(x - 1)^2 = 0` with `a > 0` must NOT report RootCollision at `a = 0`.
    let pos_a = s.assuming("a > 0", &mut b)?;
    let const_mult = run(&pos_a, "(x - 1)^2 = 0", "a", "x", Quantifier::ExistsUnique)?;
    let zero_cell = find_cell(&const_mult.conclusion().cells, r"\{0\}")?;
    assert!(!zero_cell.degeneracies.contains(&Degeneracy::RootCollision));
    Ok(())
}

#[test]
fn closed_quantifiers_systems_assumptions_and_edge_cases() -> Result<()> {
    let s = Session::default();

    let always_ex = run(&s, "x^2 + a x - 1 = 0", "a", "x", Quantifier::Exists)?;
    assert_eq!(
        always_ex.conclusion().decision,
        ParametricDecision::AlwaysTrue
    );
    assert_eq!(always_ex.conclusion().true_region, r"\mathbb{R}");
    assert_eq!(always_ex.conclusion().cells.len(), 1);

    let always_fa = run(&s, "x^2 + a^2 + 1 > 0", "a", "x", Quantifier::Forall)?;
    assert_eq!(
        always_fa.conclusion().decision,
        ParametricDecision::AlwaysTrue
    );
    let always_no = run(&s, "x^2 + a^2 + 1 < 0", "a", "x", Quantifier::Exists)?;
    assert_eq!(
        always_no.conclusion().decision,
        ParametricDecision::AlwaysFalse
    );

    let sys = r"\begin{cases} x^2 - a \le 0 \\ x \ge 1 \end{cases}";
    let ex_sys = run(&s, sys, "a", "x", Quantifier::Exists)?;
    assert_eq!(ex_sys.conclusion().true_region, r"[1,\infty)");
    assert_eq!(ex_sys.conclusion().false_region, r"(-\infty,1)");

    let pure_p = run(&s, r"a^2 - 2 \ge 0", "a", "x", Quantifier::Forall)?;
    assert_eq!(
        pure_p.conclusion().true_region,
        r"(-\infty,-\sqrt{2}] \cup [\sqrt{2},\infty)"
    );
    let taut = run(&s, "1 = 1", "a", "x", Quantifier::Forall)?;
    assert_eq!(taut.conclusion().decision, ParametricDecision::AlwaysTrue);

    let mut b = Budget::new(Limits::INTERACTIVE);
    let pos = s.assuming("a > 0", &mut b)?.assuming("x > 0", &mut b)?;
    let restricted = run(&pos, "a x = 1", "a", "x", Quantifier::ExistsUnique)?;
    assert_eq!(
        restricted.conclusion().decision,
        ParametricDecision::AlwaysTrue
    );
    assert_eq!(restricted.conclusion().domain, r"(0,\infty)");

    let bad = s.assuming("a > 1", &mut b)?.assuming("a < 0", &mut b)?;
    let inc = run(&bad, "a x = 1", "a", "x", Quantifier::Exists)?;
    assert_eq!(inc.conclusion().status, Status::Unknown);
    assert_eq!(inc.conclusion().reason, Some("inconsistent_assumptions"));
    assert_eq!(
        inc.conclusion().decision,
        ParametricDecision::InconsistentAssumptions
    );

    let greek = run(&s, r"\alpha t = 1", r"\alpha", "t", Quantifier::Cells)?;
    assert_eq!(greek.conclusion().decision, ParametricDecision::Decomposed);
    assert_eq!(greek.statement().parameter, r"\alpha");
    assert_eq!(greek.statement().variable, "t");
    Ok(())
}

#[test]
fn mixed_assumptions_restrict_fiber_not_parameter_domain() -> Result<()> {
    let s = Session::default();
    let mut b = Budget::new(Limits::INTERACTIVE);
    let mixed = s.assuming("x^2 = a", &mut b)?;

    let mixed_ex = run(&mixed, r"x^2 \ge 0", "a", "x", Quantifier::Exists)?;
    assert_eq!(
        mixed_ex.conclusion().decision,
        ParametricDecision::Conditional
    );
    assert_eq!(mixed_ex.conclusion().domain, r"\mathbb{R}");
    assert_eq!(mixed_ex.conclusion().true_region, r"[0,\infty)");
    assert_eq!(mixed_ex.conclusion().false_region, r"(-\infty,0)");
    assert!(mixed_ex.conclusion().counterexample.is_some());

    let mixed_fa = run(&mixed, "0 = 1", "a", "x", Quantifier::Forall)?;
    assert_eq!(
        mixed_fa.conclusion().decision,
        ParametricDecision::Conditional
    );
    assert_eq!(mixed_fa.conclusion().domain, r"\mathbb{R}");
    assert_eq!(mixed_fa.conclusion().true_region, r"(-\infty,0)");
    assert_eq!(mixed_fa.conclusion().false_region, r"[0,\infty)");
    assert!(mixed_fa.conclusion().counterexample.is_some());
    Ok(())
}
