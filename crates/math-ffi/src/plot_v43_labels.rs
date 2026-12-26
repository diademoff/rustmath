//! Localized 8-locale chart titles and labels for v4.3.0 2D plots.

use crate::dto::LocaleDto;

const OPT_MIN_TITLE: [&str; 8] = [
    "Global Minimum",
    "Глобальный минимум",
    "Mínimo global",
    "Minimum global",
    "Globales Minimum",
    "القيمة الصغرى المطلقة",
    "全局最小值",
    "Mínimo global",
];

const OPT_MAX_TITLE: [&str; 8] = [
    "Global Maximum",
    "Глобальный максимум",
    "Máximo global",
    "Maximum global",
    "Globales Maximum",
    "القيمة العظمى المطلقة",
    "全局最大值",
    "Máximo global",
];

const OPT_MIN_PREFIX: [&str; 8] = ["min", "мин", "mín", "min", "Min.", "صغرى", "最小值", "mín"];
const OPT_MAX_PREFIX: [&str; 8] = ["max", "макс", "máx", "max", "Max.", "عظمى", "最大值", "máx"];

const PLANAR_AREA_TITLE: [&str; 8] = [
    "Planar Region Area",
    "Площадь области",
    "Área de la región",
    "Aire de la région",
    "Flächeninhalt der Region",
    "مساحة المنطقة المستوية",
    "平面区域面积",
    "Área da região plana",
];

const AREA_LABEL: [&str; 8] = [
    "Area",
    "Площадь",
    "Área",
    "Aire",
    "Fläche",
    "المساحة",
    "面积",
    "Área",
];

const TRIG_INTERVAL_TITLE: [&str; 8] = [
    "Interval Trigonometric Graph",
    "Тригонометрический график на отрезке",
    "Gráfica trigonométrica en intervalo",
    "Courbe trigonométrique sur intervalle",
    "Trigonometrischer Graph im Intervall",
    "رسم مثلثي على فترة",
    "区间三角函数图像",
    "Gráfico trigonométrico no intervalo",
];

const SET_BUILDER_TITLE: [&str; 8] = [
    "Solution Set Graph",
    "График множества решений",
    "Gráfica del conjunto solución",
    "Graphique de l’ensemble solution",
    "Lösungsmenge-Graph",
    "رسم مجموعة الحلول",
    "解集图像",
    "Gráfico do conjunto solução",
];

const PARAM_QUANT_TITLE: [&str; 8] = [
    "Parameter Condition",
    "Условие на параметр",
    "Condición del parámetro",
    "Condition sur le paramètre",
    "Parameterbedingung",
    "شرط المعامل",
    "参数条件",
    "Condição do parâmetro",
];

const DIOPHANTINE_TITLE: [&str; 8] = [
    "Integer Lattice Solutions",
    "Целочисленная решётка решений",
    "Soluciones en la red entera",
    "Solutions sur le réseau entier",
    "Ganzzahlige Gitterlösungen",
    "الحلول الصحيحة على الشبكة",
    "整数格点解",
    "Soluções na rede inteira",
];

const ALL_REALS_LABEL: [&str; 8] = [
    "All real numbers",
    "Все вещественные числа",
    "Todos los números reales",
    "Tous les nombres réels",
    "Alle reellen Zahlen",
    "جميع الأعداد الحقيقية",
    "全体实数",
    "Todos os números reais",
];

pub(crate) fn opt_title(is_min: bool, locale: LocaleDto) -> String {
    locale
        .pick(if is_min { OPT_MIN_TITLE } else { OPT_MAX_TITLE })
        .to_owned()
}

pub(crate) fn opt_prefix(is_min: bool, locale: LocaleDto) -> &'static str {
    locale.pick(if is_min {
        OPT_MIN_PREFIX
    } else {
        OPT_MAX_PREFIX
    })
}

pub(crate) fn planar_area_title(locale: LocaleDto) -> String {
    locale.pick(PLANAR_AREA_TITLE).to_owned()
}

pub(crate) fn area_label(locale: LocaleDto) -> &'static str {
    locale.pick(AREA_LABEL)
}

pub(crate) fn trig_interval_title(locale: LocaleDto) -> String {
    locale.pick(TRIG_INTERVAL_TITLE).to_owned()
}

pub(crate) fn set_builder_title(locale: LocaleDto) -> String {
    locale.pick(SET_BUILDER_TITLE).to_owned()
}

pub(crate) fn param_quantifier_title(locale: LocaleDto) -> String {
    locale.pick(PARAM_QUANT_TITLE).to_owned()
}

pub(crate) fn diophantine_title(locale: LocaleDto) -> String {
    locale.pick(DIOPHANTINE_TITLE).to_owned()
}

pub(crate) fn all_reals_label(locale: LocaleDto) -> String {
    locale.pick(ALL_REALS_LABEL).to_owned()
}

pub(crate) fn interval_count_regime(count: usize, locale: LocaleDto) -> String {
    let suffix = if count == 1 {
        locale.pick([
            "interval",
            "интервал",
            "intervalo",
            "intervalle",
            "Intervall",
            "فترة",
            "个区间",
            "intervalo",
        ])
    } else {
        locale.pick([
            "intervals",
            "интервала",
            "intervalos",
            "intervalles",
            "Intervalle",
            "فترات",
            "个区间",
            "intervalos",
        ])
    };
    format!("{count} {suffix}")
}
