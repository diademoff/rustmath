//! A correct numerical set cannot make altered proof metadata valid.
use super::solve;
use math_core::{Constraint, Expr, MethodId, RuleId, SymbolId, verify};

#[test]
fn parameter_set_conclusions_bind_the_whole_certificate() {
    for (q, rule) in [
        (
            "{function({implies_rel},{x+1-3a>0},{2x+a>0})}",
            "param_v43_quad_solve",
        ),
        (
            "{function({exists_uniq_rel},{x},{x abs({x-2a})-1-a=0})}",
            "param_rad_abs_query",
        ),
        (
            "{function({iff_rel},{a x=a^2},{abs({x-3})>=a})}",
            "param_v43_sys_deriv_solve",
        ),
        (
            "{function({exists_rel},{function({set_in},{x},{function({set_R},{0})})},{2 sin({x})+3 cos({x})=A})}",
            "param_v43_trans_query",
        ),
    ] {
        let sol = solve(q);
        assert_eq!(sol.steps[0].rule.as_str(), rule);
        for attack in [
            "method",
            "role",
            "duplicate",
            "argument",
            "target",
            "assumption",
            "result",
        ] {
            let mut bad = sol.clone();
            match attack {
                "method" => bad.method = MethodId::QuadraticFormula,
                "role" => bad.steps[0].rule = RuleId::new("param_v43_quad_case"),
                "duplicate" => bad.steps.push(bad.steps[0].clone()),
                "argument" => bad.steps[0].args.push(Expr::int(0)),
                "target" => bad.target_vars.push(SymbolId::new("x")),
                "assumption" => {
                    bad.domain.insert(Constraint::positive(Expr::sym("x")));
                }
                _ => bad.steps[0].after = Expr::int(0),
            }
            assert_ne!(bad, sol);
            assert!(!verify(&bad).passed(), "{q} accepted a forged {attack}");
        }
    }
}

#[test]
fn root_location_cannot_be_replayed_as_an_unrelated_system_conclusion() {
    let q = "{system({=({(2-a) x^2-3a x+2a},{0})},{>({x_1},{frac({1},{2})})},{>({x_2},{frac({1},{2})})})}";
    let sol = solve(q);
    assert_eq!(sol.steps[0].rule.as_str(), "param_v43_quad_solve");
    for role in ["bogus", "param_v43_quad_case", "ineq_system_intersect"] {
        let mut bad = sol.clone();
        bad.steps[0].rule = RuleId::new(role);
        assert!(!verify(&bad).passed(), "accepted {role}");
    }
}
