//! Mapping from rendered detail cards into frozen detail DTOs.

use std::collections::BTreeMap;

use math_steps::{
    BranchConnectorCard, CalcLineCard, CaseItemCard, CriticalPointCard, DomainGuardItemCard,
    RootCheckItemCard, RootVerdictCard, SignIntervalCard, SignValueCard, StepDetailCard,
    SubProofCard,
};

use crate::api_map::{confidence_label, map_steps, to_u32};
use crate::dto::LocaleDto;
use crate::dto::TheoryCardDto;
use crate::dto_detail::{
    BranchConnectorDto, CalcLineDto, CaseItemDto, CriticalPointDto, DomainGuardItemDto,
    RootCheckItemDto, RootVerdictDto, SignChartDto, SignIntervalDto, SignValueDto, StepDetailDto,
    SubProofDto,
};

pub(crate) fn map_detail(
    detail: &StepDetailCard,
    locale: LocaleDto,
    theory_cards: &BTreeMap<String, TheoryCardDto>,
) -> StepDetailDto {
    match detail {
        StepDetailCard::Calculations { lines } => StepDetailDto::Calculations {
            lines: lines.iter().map(map_calc_line).collect(),
        },
        StepDetailCard::DomainGuards { items } => StepDetailDto::DomainGuards {
            items: items.iter().map(map_guard_item).collect(),
        },
        StepDetailCard::SubProof { proof } => StepDetailDto::SubProof {
            proof: map_subproof(proof, locale, theory_cards),
        },
        StepDetailCard::CaseSplit { connector, items } => StepDetailDto::CaseSplit {
            connector: map_connector(*connector),
            items: map_case_items(items, locale, theory_cards),
        },
        StepDetailCard::RootChecks { checks } => StepDetailDto::RootChecks {
            checks: checks.iter().map(map_root_check).collect(),
        },
        StepDetailCard::SignChart { chart } => StepDetailDto::SignChart {
            chart: SignChartDto {
                var: chart.var.clone(),
                points: chart.points.iter().map(map_point).collect(),
                intervals: chart.intervals.iter().map(map_interval).collect(),
            },
        },
    }
}

fn map_calc_line(line: &CalcLineCard) -> CalcLineDto {
    CalcLineDto {
        lhs: line.lhs.clone(),
        formula: line.formula.clone(),
        chain: line.chain.clone(),
        indeterminate: line.indeterminate.clone(),
        indeterminate_display: line.indeterminate_display.clone(),
        confidence: confidence_label(Some(line.confidence)),
        confidence_label: line.confidence_label.clone(),
    }
}

fn map_guard_item(item: &DomainGuardItemCard) -> DomainGuardItemDto {
    DomainGuardItemDto {
        constraint: item.constraint.clone(),
        simplified: item.simplified.clone(),
    }
}

fn map_root_check(item: &RootCheckItemCard) -> RootCheckItemDto {
    RootCheckItemDto {
        candidate: item.candidate.clone(),
        lhs_eval: item.lhs_eval.clone(),
        rhs_eval: item.rhs_eval.clone(),
        violated_guard: item.violated_guard.clone(),
        verdict: match item.verdict {
            RootVerdictCard::Valid => RootVerdictDto::Valid,
            RootVerdictCard::ExtraneousMismatch => RootVerdictDto::ExtraneousMismatch,
            RootVerdictCard::DomainViolation => RootVerdictDto::DomainViolation,
        },
    }
}

fn map_point(point: &CriticalPointCard) -> CriticalPointDto {
    CriticalPointDto {
        value: point.value.clone(),
        is_pole: point.is_pole,
        included: point.included,
        multiplicity: point.multiplicity,
    }
}

fn map_interval(interval: &SignIntervalCard) -> SignIntervalDto {
    SignIntervalDto {
        lower: interval.lower.clone(),
        upper: interval.upper.clone(),
        test_point: interval.test_point.clone(),
        test_value: interval.test_value.clone(),
        sign: match interval.sign {
            SignValueCard::Pos => SignValueDto::Pos,
            SignValueCard::Neg => SignValueDto::Neg,
            SignValueCard::Undefined => SignValueDto::Undefined,
        },
        selected: interval.selected,
    }
}

fn map_connector(connector: BranchConnectorCard) -> BranchConnectorDto {
    match connector {
        BranchConnectorCard::Or => BranchConnectorDto::Or,
        BranchConnectorCard::And => BranchConnectorDto::And,
    }
}

fn map_subproof(
    proof: &SubProofCard,
    locale: LocaleDto,
    theory_cards: &BTreeMap<String, TheoryCardDto>,
) -> SubProofDto {
    SubProofDto {
        problem_display: proof.problem_display.clone(),
        method_id: proof.method_id.clone(),
        method_label: proof.method_label.clone(),
        steps: map_steps(&proof.steps, locale, theory_cards),
        answer_spans: proof.answer_spans.clone(),
        domain: proof.domain.clone(),
        domain_spans: proof.domain_spans.clone(),
        confidence: confidence_label(Some(proof.confidence)),
        confidence_label: proof.confidence_label.clone(),
    }
}

fn map_case_items(
    items: &[CaseItemCard],
    locale: LocaleDto,
    theory_cards: &BTreeMap<String, TheoryCardDto>,
) -> Vec<CaseItemDto> {
    items
        .iter()
        .map(|item| map_case_item(item, locale, theory_cards))
        .collect()
}

fn map_case_item(
    item: &CaseItemCard,
    locale: LocaleDto,
    theory_cards: &BTreeMap<String, TheoryCardDto>,
) -> CaseItemDto {
    match item {
        CaseItemCard::Branch { guard, subproof } => CaseItemDto::Branch {
            guard: guard.clone(),
            subproof: map_subproof(subproof, locale, theory_cards),
        },
        CaseItemCard::Group { guard, children } => CaseItemDto::Group {
            guard: guard.clone(),
            children: map_case_items(children, locale, theory_cards),
        },
        CaseItemCard::ConditionalLeaf { branch_index } => CaseItemDto::ConditionalLeaf {
            branch_index: to_u32(*branch_index),
        },
    }
}
