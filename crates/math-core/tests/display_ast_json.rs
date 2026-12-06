//! Serde JSON round-trip tests for every `display_ast` wire variant.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::display_ast::{
    AtomKind, BinomKindDto, DelimKind, DiffRole, DisplayNode, DisplayNodeKind, EndpointDto,
    IntervalItemDto, LimitDirDto, MatrixDelim, RelOpDto, StackDelim, UnaryOp,
};

fn bx(text: &str) -> Box<DisplayNode> {
    Box::new(DisplayNode::atom(AtomKind::Symbol, text))
}

fn atom(text: &str) -> DisplayNode {
    DisplayNode::atom(AtomKind::Number, text)
}

fn bnum(text: &str) -> Box<DisplayNode> {
    Box::new(atom(text))
}

fn sd(text: &str) -> DisplayNode {
    DisplayNode::atom(AtomKind::Symbol, text)
}

fn item() -> IntervalItemDto {
    IntervalItemDto {
        lower: EndpointDto::Finite {
            value: atom("0"),
            inclusive: true,
        },
        upper: EndpointDto::PosInf,
    }
}

fn atom_kinds() -> Vec<(DisplayNodeKind, &'static str)> {
    vec![
        (
            DisplayNodeKind::Atom {
                kind: AtomKind::Number,
                text: "1".to_owned(),
            },
            "atom",
        ),
        (
            DisplayNodeKind::Sub {
                base: bx("x"),
                index: bx("i"),
            },
            "sub",
        ),
        (
            DisplayNodeKind::Unary {
                op: UnaryOp::PlusMinus,
                arg: bx("x"),
            },
            "unary",
        ),
        (
            DisplayNodeKind::PlusMinus {
                left: bx("a"),
                right: bx("b"),
            },
            "plus_minus",
        ),
        (
            DisplayNodeKind::Add {
                terms: vec![sd("x")],
            },
            "add",
        ),
    ]
}

fn algebra_kinds() -> Vec<(DisplayNodeKind, &'static str)> {
    vec![
        (
            DisplayNodeKind::Mul {
                factors: vec![sd("x")],
            },
            "mul",
        ),
        (
            DisplayNodeKind::Frac {
                num: bx("a"),
                den: bx("b"),
            },
            "frac",
        ),
        (
            DisplayNodeKind::Pow {
                base: bx("x"),
                exp: bx("n"),
            },
            "pow",
        ),
        (
            DisplayNodeKind::Root {
                degree: Some(bx("n")),
                radicand: bx("x"),
            },
            "root",
        ),
        (
            DisplayNodeKind::Delimited {
                kind: DelimKind::Abs,
                inner: bx("x"),
            },
            "delimited",
        ),
    ]
}

fn call_kinds() -> Vec<(DisplayNodeKind, &'static str)> {
    vec![
        (
            DisplayNodeKind::Func {
                name: "sin".to_owned(),
                order: 0,
                base: None,
                exp: None,
                args: vec![sd("x")],
            },
            "func",
        ),
        (
            DisplayNodeKind::Deriv {
                order: 1,
                var: Some("x".to_owned()),
                body: bx("y"),
            },
            "deriv",
        ),
        (
            DisplayNodeKind::Prime {
                order: 2,
                base: bx("y"),
            },
            "prime",
        ),
        (
            DisplayNodeKind::Limit {
                var: Some("x".to_owned()),
                point: bnum("0"),
                dir: LimitDirDto::Left,
                body: bx("x"),
            },
            "limit",
        ),
    ]
}

fn calculus_kinds() -> Vec<(DisplayNodeKind, &'static str)> {
    vec![
        (
            DisplayNodeKind::Integral {
                lower: None,
                upper: Some(bnum("1")),
                body: bx("x"),
                var: None,
            },
            "integral",
        ),
        (
            DisplayNodeKind::EvalBar {
                body: bx("x"),
                var: None,
                lower: bnum("0"),
                upper: bnum("1"),
            },
            "eval_bar",
        ),
        (
            DisplayNodeKind::Sigma {
                var: "k".to_owned(),
                lower: bnum("1"),
                upper: bnum("3"),
                body: bx("k"),
            },
            "sigma",
        ),
    ]
}

fn aggregate_kinds() -> Vec<(DisplayNodeKind, &'static str)> {
    vec![
        (
            DisplayNodeKind::Matrix {
                delim: MatrixDelim::Bar,
                augmented_col: Some(1),
                rows: vec![vec![atom("1")]],
            },
            "matrix",
        ),
        (
            DisplayNodeKind::Stack {
                delim: StackDelim::Brace,
                rows: vec![sd("x")],
            },
            "stack",
        ),
        (
            DisplayNodeKind::IntervalSet {
                items: vec![item()],
            },
            "interval_set",
        ),
        (
            DisplayNodeKind::Binom {
                kind: BinomKindDto::Choose,
                n: bx("n"),
                r: bx("k"),
            },
            "binom",
        ),
        (
            DisplayNodeKind::Rel {
                op: RelOpDto::Le,
                left: bx("x"),
                right: bnum("2"),
            },
            "rel",
        ),
    ]
}

fn every_kind() -> Vec<(DisplayNodeKind, &'static str)> {
    let mut kinds = atom_kinds();
    kinds.extend(algebra_kinds());
    kinds.extend(call_kinds());
    kinds.extend(calculus_kinds());
    kinds.extend(aggregate_kinds());
    kinds
}

#[test]
fn every_display_node_kind_roundtrips_with_its_tag() {
    let variants = every_kind();
    assert_eq!(variants.len(), 22);
    for (variant, tag) in variants {
        let original = DisplayNode::new(variant);
        let json = serde_json::to_string(&original).expect("serialize node");
        assert!(
            json.contains(&format!("\"k\":\"{tag}\"")),
            "missing tag {tag} in {json}"
        );
        let restored: DisplayNode = serde_json::from_str(&json).expect("deserialize node");
        assert_eq!(restored, original);
    }
}

#[test]
fn binom_keeps_its_kind_and_lower_argument() {
    let original = DisplayNode::new(DisplayNodeKind::Binom {
        kind: BinomKindDto::Perm,
        n: bx("n"),
        r: bx("r"),
    });
    let json = serde_json::to_string(&original).expect("serialize binom");
    assert!(json.contains("\"k\":\"binom\""));
    assert!(json.contains("\"r\":"));
    assert_eq!(
        serde_json::from_str::<DisplayNode>(&json).expect("deserialize binom"),
        original
    );
}

#[test]
fn every_endpoint_dto_roundtrips_with_its_tag() {
    let cases = [
        (EndpointDto::NegInf, "neg_inf"),
        (EndpointDto::PosInf, "pos_inf"),
        (
            EndpointDto::Finite {
                value: atom("2"),
                inclusive: true,
            },
            "finite",
        ),
    ];
    for (original, tag) in cases {
        let json = serde_json::to_string(&original).expect("serialize endpoint");
        assert!(
            json.contains(&format!("\"k\":\"{tag}\"")),
            "missing tag {tag} in {json}"
        );
        let restored: EndpointDto = serde_json::from_str(&json).expect("deserialize endpoint");
        assert_eq!(restored, original);
    }
}

#[test]
fn diff_role_is_optional_on_the_wire() {
    let plain = DisplayNode::new(DisplayNodeKind::Add { terms: Vec::new() });
    assert!(
        !serde_json::to_string(&plain)
            .expect("serialize")
            .contains("diff")
    );

    let added = DisplayNode::with_diff(
        DisplayNodeKind::Atom {
            kind: AtomKind::Symbol,
            text: "x".to_owned(),
        },
        DiffRole::Changed,
    );
    let json = serde_json::to_string(&added).expect("serialize diff");
    assert!(json.contains("\"diff\":\"changed\""));
    assert_eq!(
        serde_json::from_str::<DisplayNode>(&json).expect("deserialize diff"),
        added
    );
}
