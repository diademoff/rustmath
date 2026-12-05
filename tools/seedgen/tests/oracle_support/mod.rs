//! Shared pipeline helpers for oracle tests.

// Each test crate uses a different subset of these helpers.
#![allow(dead_code)]

use math_core::ast::Solution;
use math_core::{parse_protocol, solve, to_expr};
use math_steps::{DidacticSolution, Locale, render_solution};
use seedgen::ProblemOpts;
use seedgen::oracle_check::{MismatchCode, Observed, RenderedCard, RenderedView, check_case};
use seedgen::truth::{BuiltCase, ExpectedOutcome, PlantedRoot, PlantedTruth};

pub type TestResult = Result<(), String>;

pub fn solve_protocol(protocol: &str, opts: &ProblemOpts) -> Result<Solution, String> {
    let node = parse_protocol(protocol).map_err(|e| format!("{e:?}"))?;
    let expr = to_expr(&node).map_err(|e| format!("{e:?}"))?;
    solve(&expr, &opts.to_core_opts()).map_err(|e| format!("{e:?}"))
}

pub fn case(protocol: &str, expected: ExpectedOutcome, truth: PlantedTruth) -> BuiltCase {
    BuiltCase {
        protocol: protocol.to_owned(),
        opts: ProblemOpts::default(),
        expected,
        truth,
        var: Some("x"),
        notes: None,
    }
}

pub fn cards(card: &DidacticSolution) -> (RenderedCard<'_>, Vec<RenderedCard<'_>>) {
    let primary = RenderedCard {
        steps: card.steps.iter().map(|s| s.text.as_str()).collect(),
        answer: &card.answer,
    };
    let alts = card
        .alternatives
        .iter()
        .map(|alt| RenderedCard {
            steps: alt.steps.iter().map(|s| s.text.as_str()).collect(),
            answer: &alt.answer,
        })
        .collect();
    (primary, alts)
}

/// Runs the real pipeline, mutates the solution and the rendered view, returns the oracle code.
pub fn verdict_full(
    built: &BuiltCase,
    mutate: impl FnOnce(&mut Solution),
    tamper: impl FnOnce(&mut RenderedView<'_>),
) -> Result<Option<MismatchCode>, String> {
    let mut solution = solve_protocol(&built.protocol, &built.opts)?;
    mutate(&mut solution);
    let ru = render_solution(&solution, Locale::Ru).map_err(|e| e.to_string())?;
    let en = render_solution(&solution, Locale::En).map_err(|e| e.to_string())?;
    let ((ru, ru_alts), (en, en_alts)) = (cards(&ru), cards(&en));
    let mut rendered = RenderedView {
        ru,
        en,
        ru_alts,
        en_alts,
    };
    tamper(&mut rendered);
    let observed = Observed::Solved {
        solution: &solution,
        rendered,
    };
    Ok(check_case(built, &observed).err().map(|m| m.code))
}

pub fn verdict_with(
    built: &BuiltCase,
    mutate: impl FnOnce(&mut Solution),
) -> Result<Option<MismatchCode>, String> {
    verdict_full(built, mutate, |_| {})
}

pub fn verdict(built: &BuiltCase) -> Result<Option<MismatchCode>, String> {
    verdict_with(built, |_| {})
}

pub fn roots(values: &[f64]) -> PlantedTruth {
    PlantedTruth::Roots(
        values
            .iter()
            .map(|&value| PlantedRoot {
                value,
                multiplicity: None,
            })
            .collect(),
    )
}
