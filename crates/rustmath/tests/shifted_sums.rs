//! End-to-end tests for Stage 17c: deferred high integer powers, opaque
//! scalar linear combinations, and cell-wise shifted heterogeneous sums.
use rustmath::{Error, Query, Result, Session, Status};

const REAL: &str = r"\mathbb{R}";
const EMPTY: &str = r"\varnothing";

fn solves(cases: &[(&str, &str, &str)]) -> Result<()> {
    let s = Session::default();
    for &(expr, domain, result) in cases {
        let b = &mut s.budget();
        let checked = s.solve(expr, b).inspect_err(|e| eprintln!("{expr}: {e}"))?;
        let c = checked.conclusion();
        assert_eq!(c.status, Status::Certified, "{expr}");
        assert_eq!(c.domain, domain, "{expr}");
        assert_eq!(c.solutions.as_deref(), Some(result), "{expr}");
        let wire = checked.export(b)?;
        let q = Query::solve(&checked.statement().left);
        assert_eq!(s.verify_certificate(q, &wire, b)?, checked, "{expr}");
    }
    Ok(())
}

#[test]
fn deferred_high_powers_and_monotone_retirement_cases() -> Result<()> {
    solves(&[
        (r"x^{1991}+1=\sqrt{5-x}", r"(-\infty,5]", r"\{1\}"),
        (r"x^{1991}+1\le \sqrt{5-x}", r"(-\infty,5]", r"(-\infty,1]"),
        (r"x^{1991}+1>\sqrt{5-x}", r"(-\infty,5]", r"(1,5]"),
        (r"\sqrt{x^2+3x+6}+\sqrt{x+1}=2", r"[-1,\infty)", r"\{-1\}"),
        (r"x^{1991}=\sqrt{2-x}", r"(-\infty,2]", r"\{1\}"),
        (r"2x^{1991}+4=3\sqrt{5-x}", r"(-\infty,5]", r"\{1\}"),
        (r"(2x-1)^{1991}+1=\sqrt{5-x}", r"(-\infty,5]", r"\{1\}"),
        (
            r"x^{1991}+\sqrt[3]{x+7}=\sqrt{5-x}+1",
            r"(-\infty,5]",
            r"\{1\}",
        ),
        (r"x^{1991}+x^{1991}=2", REAL, r"\{1\}"),
    ])
}

#[test]
fn heterogeneous_transcendental_shifted_sums() -> Result<()> {
    solves(&[
        (r"2^x+x=3", REAL, r"\{1\}"),
        (r"2^x+x\le 3", REAL, r"(-\infty,1]"),
        (r"\ln(x)+x=1", r"(0,\infty)", r"\{1\}"),
        (r"\log_{2}(x)+x=3", r"(0,\infty)", r"\{2\}"),
        (r"\log_{2}(x)+x>3", r"(0,\infty)", r"(2,\infty)"),
        (r"2^x+x^{1991}=3", REAL, r"\{1\}"),
        (r"2^{x-1}+\sqrt[3]{x+7}=3", REAL, r"\{1\}"),
        (r"2^x+\sqrt{x-1}>1", r"[1,\infty)", r"[1,\infty)"),
    ])
}

#[test]
fn multi_root_and_even_high_power_shifted_sums() -> Result<()> {
    solves(&[
        (r"x^{2000}+x^{1998}=2", REAL, r"\{-1,1\}"),
        (r"x^{2000}+x^{1998}\le 2", REAL, r"[-1,1]"),
        (r"2^{x^2-1}+x^2=2", REAL, r"\{-1,1\}"),
        (r"2^{x^2-1}+x^2>2", REAL, r"(-\infty,-1) \cup (1,\infty)"),
        (r"x^{2000}=-1", REAL, EMPTY),
        (r"x^{2000}=1", REAL, r"\{-1,1\}"),
        (r"x^{1991}=-1", REAL, r"\{-1\}"),
    ])
}

#[test]
fn domain_holes_and_unproved_high_powers_fail_closed() -> Result<()> {
    solves(&[
        (
            r"x^{1991}+\frac{x-1}{x-1}=\sqrt{5-x}",
            r"(-\infty,1) \cup (1,5]",
            EMPTY,
        ),
        (
            r"x^{1991}+\sqrt[3]{x+7}+\frac{x-1}{x-1}=\sqrt{5-x}+2",
            r"(-\infty,1) \cup (1,5]",
            EMPTY,
        ),
        (
            r"x^{-2000}+x^{-1998}=2",
            r"(-\infty,0) \cup (0,\infty)",
            r"\{-1,1\}",
        ),
    ])?;
    let s = Session::default();
    for unproved in [r"x^{1991}=2", r"x^{1991}+x=3", r"2^x+x=4", r"x^{-1991}+x=2"] {
        assert!(
            s.solve(unproved, &mut s.budget()).is_err(),
            "expected fail-closed on {unproved}"
        );
    }
    Ok(())
}

#[test]
fn tampering_with_shifted_sum_levels_is_rejected() -> Result<()> {
    let s = Session::default();
    for expr in [r"x^{1991}+1=\sqrt{5-x}", r"2^x+x=3"] {
        let b = &mut s.budget();
        let checked = s.solve(expr, b)?;
        let wire = checked.export(b)?;
        let q = Query::solve(&checked.statement().left);
        assert_eq!(s.verify_certificate(q, &wire, b)?, checked);
        let mut parsed: serde_json::Value =
            serde_json::from_str(&wire).map_err(|_| Error::Invalid("exported wire JSON"))?;
        let levels = parsed["witness"]["levels"]
            .as_array_mut()
            .ok_or(Error::Invalid("witness levels array"))?;
        assert!(!levels.is_empty(), "{expr} should carry shift levels");
        levels.clear();
        let stripped = serde_json::to_string(&parsed)
            .map_err(|_| Error::Invalid("serialize tampered JSON"))?;
        assert!(
            s.verify_certificate(q, &stripped, &mut s.budget()).is_err(),
            "stripped levels must be rejected for {expr}"
        );
    }
    Ok(())
}
