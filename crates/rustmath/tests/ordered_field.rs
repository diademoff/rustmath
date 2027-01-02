use rustmath::{Goal, LeanExport, LeanProposition, Query, Session, Status};
use std::io::Write;
use std::process::{Command, Output, Stdio};

type Result<T = ()> = std::result::Result<T, Box<dyn std::error::Error>>;

fn export(q: Query<'_>, assumptions: &[&str]) -> Result<LeanExport> {
    let mut s = Session::default();
    let b = &mut s.budget();
    for a in assumptions {
        s = s.assuming(a, b)?;
    }
    let checked = s.run(q, b)?;
    let proof = checked.export_lean(b)?;
    let replay = s.verify_certificate(q, &checked.export(b)?, b)?;
    assert_eq!(proof, replay.export_lean(b)?);
    assert_eq!(proof.scope, "linearly_ordered_field");
    assert_eq!(
        proof.proposition == LeanProposition::Counterexample,
        checked.conclusion().status == Status::Disproved
    );
    for marker in ["sorry", "admit", "native_decide", "unsafe", "axiom "] {
        assert!(!proof.source.contains(marker));
    }
    Ok(proof)
}

fn lean(bin: &std::ffi::OsStr, source: &str) -> Result<Output> {
    let mut child = Command::new(bin)
        .args(["--stdin", "-j2"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    child
        .stdin
        .take()
        .ok_or("missing proof input")?
        .write_all(source.as_bytes())?;
    Ok(child.wait_with_output()?)
}

#[test]
fn export_cannot_interpolate_names_or_turn_a_refutation_into_an_identity() -> Result {
    let report = export(Query::solve(r"2\mathit{sorry}+1=0"), &[])?;
    assert_eq!(report.proposition, LeanProposition::SolutionSet);
    assert!(report.source.contains("((-1 : R) / 2)"));
    let rejected = export(Query::compare(Goal::Solutions, "x^2=x", "x=1"), &[])?;
    assert_eq!(rejected.proposition, LeanProposition::Counterexample);
    assert!(rejected.source.contains("∃ x : R, ¬"));
    let s = Session::default();
    let b = &mut s.budget();
    for query in [
        Query::solve(r"\sqrt{x}=1"),
        Query::solve("x^2=2"),
        Query::derivative("x^2", "2x"),
    ] {
        assert!(matches!(
            s.run(query, b)?.export_lean(b),
            Err(rustmath::Error::Unsupported(_))
        ));
    }
    Ok(())
}

#[test]
fn check_concrete_ordered_field_proofs_in_lean() -> Result {
    use Goal::{Common, Implies, Solutions, Strict};
    let questions: &[(Query<'_>, &[&str])] = &[
        (Query::solve("2x+1=0"), &[]),
        (Query::solve("x^2-5x+6=0"), &[]),
        (Query::solve(r"x^2-5x+6\le 0"), &[]),
        (Query::solve(r"\frac{x+2}{x-1}>0"), &[]),
        (Query::solve(r"\frac{x^2-1}{x-1}=x+1"), &[]),
        (Query::solve("0.5x=1"), &["x>0"]),
        (Query::solve(r"x=0\lor 1/x>0"), &[]),
        (Query::solve(r"x\ne0\land 1/x<0"), &[]),
        (Query::solve(r"\operatorname{require}(x=1,1/x)"), &[]),
        (Query::sign("1/x"), &[]),
        (Query::sign("x^2-5x+6"), &[]),
        (Query::compare(Strict, "x/x", "1"), &["x>0"]),
        (Query::compare(Common, "x/x", "1"), &[]),
        (Query::compare(Common, "x/x", "x"), &["x>2"]),
        (Query::compare(Common, "x=0", "1/x=1"), &["x>0"]),
        (Query::compare(Strict, "x/x", "1"), &[]),
        (Query::compare(Solutions, "x^2=x", "x=1"), &[]),
        (Query::compare(Implies, "x=1", "x^2=x"), &[]),
        (Query::compare(Strict, r"x=0\lor x=1", "x^2=x"), &[]),
        (Query::compare(Strict, r"x\ne 0\land 1/x=1", "x=1"), &[]),
        (Query::compare(Solutions, "x/x=1", r"x\ne 0"), &[]),
        (Query::solve("1/0=0"), &[]),
        (Query::solve("1=1"), &[]),
        (Query::solve(r"\neg(x=0)"), &[]),
        (Query::solve(r"x^{-1}=2"), &[]),
        (Query::solve(r"x^{0}=1"), &[]),
        (Query::solve(r"3x+1>0"), &[]),
        (Query::solve(r"(x-2)(x+1)=0"), &[]),
        (Query::solve(r"x=1\implies x/x=1"), &[]),
        (Query::solve(r"x=0\Leftrightarrow 1/x=2"), &[]),
        (Query::solve(r"x^2\ge 0"), &[]),
        (Query::solve(r"x^2<0"), &[]),
        (Query::solve(r"(x^2-1)/(x-1)=x+1"), &["x>1"]),
        (Query::sign("x^2"), &[]),
        (Query::compare(Strict, "2(x+1)", "2x+2"), &[]),
        (Query::compare(Common, "x^2/x", "x"), &[]),
        (Query::compare(Strict, "x^2=1", "x=1"), &[]),
        (Query::solve("|x|=1"), &[]),
        (Query::solve(r"|x-1|\le 2"), &[]),
        (Query::solve(r"|x|\ge 0"), &[]),
        (Query::solve("|1/x|>0"), &[]),
        (Query::compare(Strict, "|x|", "x"), &[]),
    ];
    let mut all = String::from("import Std\n");
    for (i, (query, assumptions)) in questions.iter().enumerate() {
        let artifact = export(*query, assumptions).map_err(|e| format!("case {i}: {e}"))?;
        let text = artifact
            .source
            .strip_prefix("import Std\n")
            .ok_or("missing import")?;
        all.push_str(&format!("\nnamespace Case{i}\n{text}end Case{i}\n"));
    }
    run_checked(&all, questions.len())
}

fn run_checked(all: &str, count: usize) -> Result {
    let Some(bin) = std::env::var_os("RUSTMATH_LEAN_BIN") else {
        return Ok(());
    };
    let result = lean(&bin, all)?;
    let log = String::from_utf8(result.stdout)?;
    assert!(
        result.status.success(),
        "{} {log}",
        String::from_utf8_lossy(&result.stderr)
    );
    check_axioms(&log, count)
}

fn check_axioms(log: &str, expected: usize) -> Result {
    let mut reports = 0;
    for line in log.lines() {
        if line.contains("does not depend on any axioms") {
            reports += 1;
        } else if let Some((_, list)) = line.split_once("depends on axioms: ") {
            let names = list
                .strip_prefix('[')
                .and_then(|s| s.strip_suffix(']'))
                .ok_or("missing axioms")?;
            for name in names.split(',') {
                assert!(
                    matches!(name.trim(), "propext" | "Classical.choice" | "Quot.sound"),
                    "{line}"
                );
            }
            reports += 1;
        }
    }
    assert_eq!(reports, expected, "{log}");
    Ok(())
}

#[test]
fn altered_answers_guards_and_counterexamples_are_rejected_by_lean() -> Result {
    for (q, before, wrong) in [
        (Query::solve("2x+1=0"), "((-1 : R) / 2)", "((1 : R) / 2)"),
        (Query::solve("x>0"), "((0 : R) < x)", "((0 : R) ≤ x)"),
        (Query::solve("x/x=1"), "(x ≠ 0)", "True"),
        (
            Query::compare(Goal::Solutions, "x^2=x", "x=1"),
            "⟨(0 : R)",
            "⟨(1 : R)",
        ),
    ] {
        let artifact = export(q, &[])?;
        let altered = artifact.source.replace(before, wrong);
        assert_ne!(artifact.source, altered, "{q:?}");
        if let Some(bin) = std::env::var_os("RUSTMATH_LEAN_BIN") {
            let output = lean(&bin, &altered)?;
            assert!(!output.status.success(), "{q:?}");
            let stdout = String::from_utf8(output.stdout)?;
            assert!(
                stdout.contains("`grind` failed") || stdout.contains("`grind` has failed"),
                "{q:?}: {stdout}"
            );
        }
    }
    Ok(())
}

#[test]
fn semantic_models_have_no_unchecked_axioms() -> Result {
    for (model, count) in [
        (
            include_str!("../../../formal/lean/PredicateSemantics.lean"),
            7,
        ),
        (include_str!("../../../formal/lean/PartialScalar.lean"), 9),
        (include_str!("../../../formal/lean/RootGrid.lean"), 2),
        (include_str!("../../../formal/lean/SqrtGrid.lean"), 2),
        (include_str!("../../../formal/lean/AffineCert.lean"), 4),
        (include_str!("../../../formal/lean/Section.lean"), 21),
        (include_str!("../../../formal/lean/RationalImage.lean"), 3),
    ] {
        for marker in ["sorry", "admit", "axiom ", "native_decide", "unsafe"] {
            assert!(!model.contains(marker));
        }
        assert_eq!(model.matches("#print axioms").count(), count);
        run_checked(model, count)?;
    }
    Ok(())
}

const ATOM: [&str; 3] = ["0=0", "0=1", "1/0=0"];

fn add_proof(text: &mut String, idx: usize, query: Query<'_>, expected: Status) -> Result {
    let s = Session::default();
    let b = &mut s.budget();
    let report = s.run(query, b)?;
    assert_eq!(report.conclusion().status, expected, "{query:?}");
    if expected == Status::Unknown {
        assert_eq!(report.conclusion().reason, Some("no_common_domain"));
        assert!(report.export_lean(b).is_err());
    } else {
        let proof = report.export_lean(b)?;
        let body = proof
            .source
            .strip_prefix("import Std\n")
            .ok_or("missing import")?;
        text.push_str(&format!(
            "\nnamespace Predicate{idx}\n{body}end Predicate{idx}\n"
        ));
    }
    Ok(())
}

/// Row and column order is true, false, undefined. Use explicit truth
/// tables independent of the paired propositions and the checker's logic.
#[test]
fn all_predicate_operators_agree_with_their_truth_tables() -> Result {
    let mut text = String::from("import Std\n");
    let mut index = 0;
    for (op, table) in [
        (r"\land", [0, 1, 2, 1, 1, 1, 2, 1, 2]),
        (r"\lor", [0, 0, 0, 0, 1, 2, 0, 2, 2]),
        (r"\implies", [0, 1, 2, 0, 0, 0, 0, 2, 2]),
        (r"\iff", [0, 1, 2, 1, 0, 2, 2, 2, 2]),
    ] {
        for (i, result) in table.into_iter().enumerate() {
            let input = format!("({}){op}({})", ATOM[i / 3], ATOM[i % 3]);
            let query = Query::compare(Goal::Strict, &input, ATOM[result]);
            add_proof(&mut text, index, query, Status::Certified)?;
            index += 1;
        }
    }
    for (i, result) in [1, 0, 2].into_iter().enumerate() {
        let input = format!(r"\neg({})", ATOM[i]);
        let query = Query::compare(Goal::Strict, &input, ATOM[result]);
        add_proof(&mut text, index, query, Status::Certified)?;
        index += 1;
    }
    run_checked(&text, index)
}

#[test]
fn truth_set_domain_and_implication_checks_have_distinct_meanings() -> Result {
    use Status::{Certified as Y, Disproved as N, Unknown as U};
    let mut text = String::from("import Std\n");
    let mut index = 0;
    for (goal, table) in [
        (Goal::Strict, [Y, N, N, N, Y, N, N, N, Y]),
        (Goal::Common, [Y, N, U, N, Y, U, U, U, U]),
        (Goal::Solutions, [Y, N, N, N, Y, Y, N, Y, Y]),
        (Goal::Implies, [Y, N, N, Y, Y, Y, Y, Y, Y]),
    ] {
        for (i, result) in table.into_iter().enumerate() {
            let query = Query::compare(goal, ATOM[i / 3], ATOM[i % 3]);
            add_proof(&mut text, index, query, result)?;
            index += usize::from(result != U);
        }
    }
    assert_eq!(index, 31);
    run_checked(&text, index)
}

#[test]
fn abs_and_linear_systems_export_clean_lean_without_name_injection() -> Result {
    let s = Session::default();
    let b = &mut s.budget();
    let abs_proof = export(Query::solve("|x-1|=2"), &[])?;
    assert!(abs_proof.source.contains("open Classical in"));
    assert!(abs_proof.source.contains("if (0 : R) ≤"));
    assert!(abs_proof.source.contains("trichotomy"));

    let mut all = String::from("import Std\n");
    let systems: &[(&str, &[&str])] = &[
        (r"\begin{cases}2x+y=5\\x-y=1\end{cases}", &["x", "y"]),
        (r"\begin{cases}2x+y=3\\4x+2y=6\end{cases}", &["x", "y"]),
        (r"\begin{pmatrix}2&1&5\\1&-1&1\end{pmatrix}", &["x", "y"]),
        (r"\begin{cases}x=y\\2x-2y=1\end{cases}", &["x", "y"]),
        ("0=0", &["x", "y"]),
        (r"2\mathit{sorry}+y=1", &[r"\mathit{sorry}", "y"]),
        (
            "2a+k=3",
            &["a", "b", "c", "d", "e", "f", "g", "h", "i", "j", "k"],
        ),
    ];
    for (i, &(src, vars)) in systems.iter().enumerate() {
        let checked = s.solve_linear(src, vars, b)?;
        let lean_out = checked.export_lean(b)?;
        if vars.len() == 11 {
            assert!(
                lean_out
                    .source
                    .contains("∀ x0 _x1 _x2 _x3 _x4 _x5 _x6 _x7 _x8 _x9 x10 : R,"),
                "{}",
                lean_out.source
            );
        }
        let replayed = s.verify_linear_certificate(src, vars, &checked.export(b)?, b)?;
        assert_eq!(lean_out, replayed.export_lean(b)?);
        assert_eq!(lean_out.proposition, LeanProposition::LinearSystem);
        assert_eq!(lean_out.scope, "linearly_ordered_field");
        for forbidden in ["sorry", "admit", "native_decide", "unsafe", "axiom "] {
            assert!(!lean_out.source.contains(forbidden), "{src}");
        }
        let body = lean_out
            .source
            .strip_prefix("import Std\n")
            .ok_or("missing import")?;
        all.push_str(&format!("\nnamespace Linear{i}\n{body}end Linear{i}\n"));
    }
    run_checked(&all, systems.len())
}
