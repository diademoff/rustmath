//! Localized M4 label text for the answer renderers.

use crate::Locale;
use math_core::{Asymptote, Completeness, ConicKind, ConvergenceVerdict, OdeForm, SeriesTestKind};

macro_rules! bilingual {
    ($locale:expr, $en:literal, $ru:literal $(, $args:expr)*) => {
        match $locale {
            Locale::En => format!($en $(, $args)*),
            Locale::Ru => format!($ru $(, $args)*),
        }
    };
}

pub(super) fn verdict_text(verdict: ConvergenceVerdict, locale: Locale) -> String {
    let (en, ru) = match verdict {
        ConvergenceVerdict::ConvergesAbsolutely => ("converges absolutely", "сходится абсолютно"),
        ConvergenceVerdict::ConvergesConditionally => {
            ("converges conditionally", "сходится условно")
        }
        ConvergenceVerdict::Diverges => ("diverges", "расходится"),
        _ => ("unknown verdict", "неизвестный результат"),
    };
    bilingual!(locale, "{en}", "{ru}")
}

pub(super) fn series_test_text(test: SeriesTestKind, locale: Locale) -> String {
    let (en, ru) = match test {
        SeriesTestKind::DirectFinite => ("direct finite sum", "прямая конечная сумма"),
        SeriesTestKind::Telescoping => ("telescoping sum", "телескопическая сумма"),
        SeriesTestKind::Geometric => ("geometric series", "геометрический ряд"),
        SeriesTestKind::PSeries => ("p-series", "обобщённый гармонический ряд"),
        SeriesTestKind::NthTermDivergence => {
            ("nth-term divergence", "расходимость по общему члену")
        }
        SeriesTestKind::RatioTest => ("ratio test", "признак Даламбера"),
        SeriesTestKind::RootTest => ("root test", "радикальный признак Коши"),
        SeriesTestKind::AlternatingLeibniz => ("Leibniz test", "признак Лейбница"),
        SeriesTestKind::LimitComparison => ("limit comparison", "предельный признак сравнения"),
        _ => ("unknown test", "неизвестный признак"),
    };
    bilingual!(locale, "{en}", "{ru}")
}

pub(super) fn conic_kind_text(kind: ConicKind, locale: Locale) -> String {
    let (en, ru) = match kind {
        ConicKind::Circle => ("circle", "окружность"),
        ConicKind::Ellipse => ("ellipse", "эллипс"),
        ConicKind::Parabola => ("parabola", "парабола"),
        ConicKind::Hyperbola => ("hyperbola", "гипербола"),
        ConicKind::DegeneratePoint => ("degenerate point", "вырожденная точка"),
        ConicKind::DegenerateLines => ("degenerate lines", "вырожденные прямые"),
        ConicKind::DegenerateEmpty => ("degenerate empty set", "вырожденное пустое множество"),
        _ => ("unknown conic", "неизвестная кривая"),
    };
    bilingual!(locale, "{en}", "{ru}")
}

pub(super) fn parity_text(parity: math_core::Parity, locale: Locale) -> String {
    let (en, ru) = match parity {
        math_core::Parity::Even => ("even parity", "чётная"),
        math_core::Parity::Odd => ("odd parity", "нечётная"),
        math_core::Parity::Neither => ("neither even nor odd", "общего вида"),
        _ => ("unknown parity", "неизвестная чётность"),
    };
    bilingual!(locale, "{en}", "{ru}")
}

pub(super) fn asymptote_text(item: &Asymptote, locale: Locale) -> String {
    let (en, ru) = match item.kind {
        math_core::AsymptoteKind::Vertical => ("vertical asymptote", "вертикальная асимптота"),
        math_core::AsymptoteKind::Horizontal => {
            ("horizontal asymptote", "горизонтальная асимптота")
        }
        math_core::AsymptoteKind::Oblique => ("oblique asymptote", "наклонная асимптота"),
        _ => ("asymptote", "асимптота"),
    };
    let expr = &item.expr;
    bilingual!(locale, "{en} {expr}", "{ru} {expr}")
}

pub(super) fn extremum_text(item: &math_core::Extremum, locale: Locale) -> String {
    match (item.kind, locale) {
        (math_core::ExtremumKind::LocalMin, Locale::En) => {
            format!("local minimum at x = {} (y = {})", item.x, item.y)
        }
        (math_core::ExtremumKind::LocalMin, Locale::Ru) => {
            format!("локальный минимум при x = {} (y = {})", item.x, item.y)
        }
        (math_core::ExtremumKind::LocalMax, Locale::En) => {
            format!("local maximum at x = {} (y = {})", item.x, item.y)
        }
        (math_core::ExtremumKind::LocalMax, Locale::Ru) => {
            format!("локальный максимум при x = {} (y = {})", item.x, item.y)
        }
        (_, Locale::En) => format!("extremum at x = {}", item.x),
        (_, Locale::Ru) => format!("экстремум при x = {}", item.x),
    }
}

pub(super) fn ode_form_text(form: OdeForm, locale: Locale) -> String {
    let (en, ru) = match form {
        OdeForm::Explicit => ("explicit solution", "явное решение"),
        OdeForm::Implicit => ("implicit solution", "неявное решение"),
        OdeForm::Particular => ("particular solution", "частное решение"),
        _ => ("unknown solution form", "неизвестная форма решения"),
    };
    bilingual!(locale, "{en}", "{ru}")
}

pub(super) fn completeness_text(completeness: Completeness, locale: Locale) -> String {
    let (en, ru) = match completeness {
        Completeness::Complete => ("complete", "полное"),
        Completeness::SoundOnly => ("sound only", "частичное"),
        _ => ("unknown completeness", "неизвестная полнота"),
    };
    bilingual!(locale, "{en}", "{ru}")
}
