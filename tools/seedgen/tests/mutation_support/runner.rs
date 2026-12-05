//! Family-by-family baseline + mutation sweep runner for `seedgen_mutation_gate`.

use std::collections::BTreeMap;

use math_core::ast::{Answer, Constraint, Expr, Solution, SymbolId};
use math_core::{parse_protocol, solve, to_expr};
use math_steps::{DidacticSolution, Locale, render_solution};
use seedgen::coverage::scale_for_sample;
use seedgen::oracle_check::{MismatchCode, Observed, RenderedView, check_case};
use seedgen::registry::{FamilySpec, build_family};
use seedgen::truth::BuiltCase;

use super::{MutationClass, apply_solved_mutation};
use crate::oracle_support::cards;

/// Per-class application and kill accounting.
#[derive(Default)]
pub struct ClassStats {
    pub applied: usize,
    pub killed: usize,
    pub survivors: Vec<String>,
}

fn view_of<'a>(ru: &'a DidacticSolution, en: &'a DidacticSolution) -> RenderedView<'a> {
    let ((ru_card, ru_alts), (en_card, en_alts)) = (cards(ru), cards(en));
    RenderedView {
        ru: ru_card,
        en: en_card,
        ru_alts,
        en_alts,
    }
}

/// True iff `code` is the intended [`MismatchCode`] for `class` (rejects accidental wrong-stage errors).
fn expected_code_matches(class: MutationClass, code: MismatchCode) -> bool {
    match class {
        MutationClass::ShiftExactValue
        | MutationClass::NegateAnswer
        | MutationClass::PerturbRoot => code == MismatchCode::Value,
        MutationClass::DropRoot => code == MismatchCode::RootCount,
        MutationClass::FlipIntervalBoundary => code == MismatchCode::IntervalBoundary,
        MutationClass::InvertIntervalComplement => matches!(
            code,
            MismatchCode::IntervalProbe
                | MismatchCode::IntervalBoundary
                | MismatchCode::UnplantedEndpoint
        ),
        MutationClass::CorruptSystemAssignment => {
            matches!(code, MismatchCode::SystemValue | MismatchCode::Residual)
        }
        MutationClass::FlipDivergenceKind | MutationClass::CorruptOutcomeKind => {
            code == MismatchCode::OutcomeKind
        }
        MutationClass::BreakRuEnStepParity => code == MismatchCode::StepParity,
        MutationClass::InjectLeakedVar => code == MismatchCode::VarLeak,
    }
}

/// Runs baseline verification + all applicable mutation classes for `(spec, k)`.
pub fn run_family_seed(
    spec: &'static FamilySpec,
    k: usize,
    seeds_per_family: usize,
    stats: &mut BTreeMap<MutationClass, ClassStats>,
) -> Result<usize, String> {
    let scale = scale_for_sample(k, seeds_per_family);
    let (_, built) = build_family(spec, k as u64, scale, None, None)?;
    let expr = to_expr(&parse_protocol(&built.protocol).map_err(|e| format!("{e:?}"))?)
        .map_err(|e| format!("{e:?}"))?;
    let mut fam_applied = 0usize;
    match solve(&expr, &built.opts.to_core_opts()) {
        Ok(sol) => {
            let ru = render_solution(&sol, Locale::Ru).map_err(|e| e.to_string())?;
            let en = render_solution(&sol, Locale::En).map_err(|e| e.to_string())?;
            let view = view_of(&ru, &en);
            check_case(
                &built,
                &Observed::Solved {
                    solution: &sol,
                    rendered: view.clone(),
                },
            )
            .map_err(|m| format!("baseline failed on {}:{k}: {m:?}", spec.id))?;
            fam_applied += sweep_solved_classes(spec.id, k, &built, &sol, &view, stats);
        }
        Err(unsup) => {
            check_case(&built, &Observed::Unsupported(&unsup))
                .map_err(|m| format!("unsupported baseline failed on {}: {m:?}", spec.id))?;
            let class = MutationClass::CorruptOutcomeKind;
            let entry = stats.entry(class).or_default();
            entry.applied += 1;
            fam_applied += 1;
            match check_case(&built, &Observed::ParseError).err() {
                Some(m) if expected_code_matches(class, m.code) => entry.killed += 1,
                other => entry.survivors.push(format!("{}:{k} ({other:?})", spec.id)),
            }
        }
    }
    if !spec.allowed_vars.is_empty() && k < 3 {
        fam_applied += sweep_var_leak(spec, k as u64, scale, stats)?;
    }
    Ok(fam_applied)
}

fn sweep_solved_classes(
    fam_id: &str,
    k: usize,
    built: &BuiltCase,
    solution: &Solution,
    base_view: &RenderedView<'_>,
    stats: &mut BTreeMap<MutationClass, ClassStats>,
) -> usize {
    let mut count = 0usize;
    for &class in MutationClass::ALL {
        if class == MutationClass::InjectLeakedVar {
            continue;
        }
        let (mut sol_mut, mut view_mut) = (solution.clone(), base_view.clone());
        if !apply_solved_mutation(class, built, &mut sol_mut, &mut view_mut) {
            continue;
        }
        count += 1;
        let entry = stats.entry(class).or_default();
        entry.applied += 1;
        let obs = Observed::Solved {
            solution: &sol_mut,
            rendered: view_mut,
        };
        match check_case(built, &obs).err() {
            Some(m) if expected_code_matches(class, m.code) => entry.killed += 1,
            other => {
                entry
                    .survivors
                    .push(format!("{fam_id}:{k} ({other:?}, {})", built.protocol));
            }
        }
    }
    count
}

fn sweep_var_leak(
    spec: &'static FamilySpec,
    seed: u64,
    scale: u32,
    stats: &mut BTreeMap<MutationClass, ClassStats>,
) -> Result<usize, String> {
    let Some(&alt_var) = spec.allowed_vars.iter().find(|&&v| v != "x") else {
        return Ok(0);
    };
    let (_, mut built) = build_family(spec, seed, scale, Some(alt_var), None)?;
    let expr = to_expr(&parse_protocol(&built.protocol).map_err(|e| format!("{e:?}"))?)
        .map_err(|e| format!("{e:?}"))?;
    let entry = stats.entry(MutationClass::InjectLeakedVar).or_default();
    entry.applied += 1;
    let code = match solve(&expr, &built.opts.to_core_opts()) {
        Ok(mut sol) => {
            let ru = render_solution(&sol, Locale::Ru).map_err(|e| e.to_string())?;
            let en = render_solution(&sol, Locale::En).map_err(|e| e.to_string())?;
            let view = view_of(&ru, &en);
            check_case(
                &built,
                &Observed::Solved {
                    solution: &sol,
                    rendered: view.clone(),
                },
            )
            .map_err(|m| format!("var=t baseline failed on {}: {m:?}", spec.id))?;
            inject_var_leak(seed, &mut built, Some(&mut sol));
            check_case(
                &built,
                &Observed::Solved {
                    solution: &sol,
                    rendered: view,
                },
            )
            .err()
            .map(|m| m.code)
        }
        Err(unsup) => {
            check_case(&built, &Observed::Unsupported(&unsup))
                .map_err(|m| format!("var=t unsupported failed on {}: {m:?}", spec.id))?;
            inject_var_leak(seed, &mut built, None);
            check_case(&built, &Observed::Unsupported(&unsup))
                .err()
                .map(|m| m.code)
        }
    };
    if code == Some(MismatchCode::VarLeak) {
        entry.killed += 1;
    } else {
        entry
            .survivors
            .push(format!("{}:{seed} ({code:?})", spec.id));
    }
    Ok(1)
}

/// Cycles all 3 leak channels across `seed % 3`: `0` -> steps, `1` -> protocol, `2` -> answer.
fn inject_var_leak(seed: u64, case: &mut BuiltCase, solution: Option<&mut Solution>) {
    let Some(sol) = solution else {
        inject_protocol_x(case);
        return;
    };
    match seed % 3 {
        0 => {
            if let Some(step) = sol.steps.first_mut() {
                step.args.push(Expr::sym("x"));
            } else {
                sol.target_vars.push(SymbolId::new("x"));
            }
        }
        1 => inject_protocol_x(case),
        _ => {
            if !inject_answer_x(&mut sol.answer) {
                sol.target_vars.push(SymbolId::new("x"));
            }
        }
    }
}

fn inject_protocol_x(case: &mut BuiltCase) {
    if let Some(stripped) = case.protocol.strip_suffix('}') {
        case.protocol = format!("{stripped}+0*x}}");
    } else {
        case.protocol.push_str("+x");
    }
}

fn inject_answer_x(answer: &mut Answer) -> bool {
    let zero_x = || Expr::mul(vec![Expr::int(0), Expr::sym("x")]);
    match answer {
        Answer::Expr(e) | Answer::Antiderivative { expr: e, .. } => {
            *e = Expr::add(vec![e.clone(), zero_x()]);
            true
        }
        Answer::RootSet { roots, .. } => {
            let Some(first) = roots.first_mut() else {
                return false;
            };
            first.expr = Expr::add(vec![first.expr.clone(), zero_x()]);
            true
        }
        Answer::IntervalSet { var, .. } => {
            *var = SymbolId::new("x");
            true
        }
        Answer::SystemSolution { assignments, .. } => {
            let Some((_, e)) = assignments.iter_mut().next() else {
                return false;
            };
            *e = Expr::add(vec![e.clone(), zero_x()]);
            true
        }
        Answer::Conditional { branches } => branches
            .first_mut()
            .is_some_and(|b| inject_answer_x(&mut b.answer)),
        Answer::Identity(domain) => {
            domain
                .constraints
                .insert(Constraint::non_zero(Expr::sym("x")));
            true
        }
        _ => false,
    }
}
