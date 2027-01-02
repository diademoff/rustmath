mod support;
use serde_json::json;
use support::{Client, Result};

#[test]
fn parametric_decomposition_quantifiers_and_replay() -> Result {
    let mut c = Client::new()?;

    // Irrational critical parameter points a = +-sqrt(2).
    let res = c.call(
        "parametric",
        json!({
            "expression": r"x^2 + a x + \frac{1}{2} = 0",
            "parameter": "a",
            "variable": "x",
            "quantifier": "exists_unique",
            "detail": "proof",
            "include": ["cells"]
        }),
    )?;
    assert_eq!(res["status"], "certified");
    assert_eq!(res["decision"], "conditional");
    assert_eq!(res["claim"]["goal"], "parametric");
    assert_eq!(res["claim"]["parameter"], "a");
    assert_eq!(res["claim"]["variable"], "x");
    assert_eq!(res["claim"]["quantifier"], "exists_unique");
    assert_eq!(res["true_region"], r"\{-\sqrt{2},\sqrt{2}\}");
    assert!(res["points"].is_array());
    assert!(res["cells"].is_array());

    // Replay directly from returned claim + certificate.
    let mut req = res["claim"].clone();
    req["certificate"] = res["certificate"].clone();
    let replay = c.call("verify_certificate", req.clone())?;
    assert_eq!(replay["true_region"], res["true_region"]);
    assert_eq!(replay["cells"], res["cells"]);

    // Tampering any claim field must fail replay.
    for (field, val) in [
        ("quantifier", json!("exists")),
        ("parameter", json!("b")),
        ("left", json!("x^2 + a x + 1 = 0")),
        ("assumptions", json!(["a > 0"])),
    ] {
        let mut bad = req.clone();
        bad[field] = val;
        assert_eq!(
            c.invoke("verify_certificate", bad, true)?["code"],
            "rejected_evidence"
        );
    }

    // Tampering the certificate report must fail replay.
    let mut bad_cert = req.clone();
    bad_cert["certificate"]["report"]["decision"] = json!("always_true");
    assert_eq!(
        c.invoke("verify_certificate", bad_cert, true)?["code"],
        "rejected_evidence"
    );
    Ok(())
}

#[test]
fn parametric_assumptions_degeneracies_and_validation() -> Result {
    let mut c = Client::new()?;

    let deg = c.call(
        "parametric",
        json!({
            "expression": r"\frac{1}{a x} > 0",
            "parameter": "a",
            "variable": "x",
            "quantifier": "exists",
            "detail": "proof"
        }),
    )?;
    assert_eq!(deg["status"], "certified");
    assert_eq!(deg["true_region"], r"(-\infty,0) \cup (0,\infty)");
    assert_eq!(deg["undefined_region"], r"\{0\}");
    assert_eq!(
        deg["cells"][1]["degeneracies"][0],
        "leading_coefficient_zero"
    );

    let restricted = c.call(
        "parametric",
        json!({
            "expression": "a x = 1",
            "parameter": "a",
            "variable": "x",
            "quantifier": "exists",
            "assumptions": ["a > 0"],
            "detail": "proof"
        }),
    )?;
    assert_eq!(restricted["decision"], "always_true");
    assert_eq!(restricted["domain"], r"(0,\infty)");
    let mut replay_req = restricted["claim"].clone();
    replay_req["certificate"] = restricted["certificate"].clone();
    let replayed = c.call("verify_certificate", replay_req)?;
    assert_eq!(replayed["decision"], "always_true");

    // Validation rejections.
    assert_eq!(
        c.invoke(
            "parametric",
            json!({"expression": "a x = 1", "parameter": "a", "variable": "a"}),
            true
        )?["code"],
        "invalid_request"
    );
    assert_eq!(
        c.invoke(
            "verify_certificate",
            json!({
                "goal": "solve",
                "left": "x = 1",
                "parameter": "a",
                "certificate": {}
            }),
            true
        )?["code"],
        "invalid_request"
    );
    Ok(())
}

#[test]
fn parametric_works_with_preset_session_variable_latex() -> Result {
    let mut c = Client::new()?;
    let sid =
        c.call("session", json!({"action": "open", "variable": "x_{12}"}))?["session"].clone();
    let sess_res = c.call(
        "parametric",
        json!({
            "session": sid,
            "expression": "a x_{12} = 1",
            "parameter": "a",
            "variable": "x_{12}",
            "quantifier": "exists",
            "detail": "proof"
        }),
    )?;
    assert_eq!(sess_res["true_region"], r"(-\infty,0) \cup (0,\infty)");
    let sess_replay = c.call(
        "verify_certificate",
        json!({
            "session": sid,
            "goal": "parametric",
            "parameter": "a",
            "quantifier": "exists",
            "left": sess_res["claim"]["left"],
            "certificate": sess_res["certificate"]
        }),
    )?;
    assert_eq!(sess_replay["true_region"], sess_res["true_region"]);
    Ok(())
}
