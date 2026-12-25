//! Structural keyboard input. Only rows need operator binding; slots never pass through a lexer.
use super::{grammar, infix, keywords};
use crate::ast::{CoreNode, CoreNodeType as Kind, ParseError};
use serde::{Deserialize, Serialize};

/// Versioned, untrusted editor tree.
#[derive(Clone, Debug, Eq, PartialEq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct EditorAst {
    version: u8,
    root: Node,
}

#[derive(Clone, Debug, Eq, PartialEq, Deserialize, Serialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
enum Node {
    Row(Vec<Node>),
    Sign(String),
    Number(String),
    Symbol(String),
    Constant(String),
    Call { name: String, args: Vec<Node> },
}

fn invalid() -> ParseError {
    ParseError::new("invalid_editor_ast", 0, "invalid editor tree or version")
}

// Some legacy converters read only the slots they need. Never discard an editor slot.
fn valid_call(name: &str, count: usize) -> bool {
    match name {
        "group" | "root2" | "abs" | "ln" | "log10" | "exp" | "sin" | "cos" | "tan" | "cot"
        | "sec" | "csc" | "asin" | "acos" | "atan" | "acot" | "asec" | "acsc" | "sinh" | "cosh"
        | "tanh" | "coth" | "sech" | "csch" | "asinh" | "acosh" | "atanh" | "acoth" | "asech"
        | "acsch" | "factorial" | "percent" | "deg" | "derivation_prime" | "derivation2_prime"
        | "det" | "real" | "imag" | "conj" | "prime_factor" | "factor" | "lu" | "qr"
        | "gram_schmidt" | "nullspace" | "colspace" | "floor" | "ceil" | "erf" | "Si" | "Ci"
        | "Ei" | "li" | "fresnels" | "fresnelc" => count == 1,
        "frac" | "root" | "pow" | "log" | "choose" | "permutation" | "derivation_diff"
        | "integral" | "dot" | "cross" | "mod" => count == 2,
        "mfrac" | "nderivation_diff" | "lim" | "lim_left" | "lim_right" | "eval_expr" => count == 3,
        "integral_def" | "sigma_def" => count == 4,
        "function" => matches!(count, 2..=4),
        "system" | "mat" | "mat_row" | "grad" | "gcd" | "lcm" | "polydiv" | "taylor"
        | "maclaurin" | "laplace" | "ilaplace" => count > 0,
        _ => false,
    }
}

impl EditorAst {
    /// Validate the transport and lower into the same tree as the keyboard grammar.
    ///
    /// # Errors
    /// Rejects unsupported versions, malformed slots and excessive nesting or size.
    pub fn to_node(&self) -> Result<CoreNode, ParseError> {
        if self.version != 1 {
            return Err(invalid());
        }
        let mut budget = 4096;
        let root = self.root.lower(0, &mut budget)?;
        check_depth(&root, 0)?;
        Ok(root)
    }
}

impl Node {
    fn lower(&self, depth: usize, budget: &mut usize) -> Result<CoreNode, ParseError> {
        infix::check_depth(depth)?;
        *budget = budget.checked_sub(1).ok_or_else(invalid)?;
        match self {
            Self::Number(s) if s.len() <= 1024 && !s.starts_with('-') && keywords::is_number(s) => {
                Ok(CoreNode::leaf(Kind::Constant, s.clone()))
            }
            Self::Symbol(s)
                if s.len() <= 128
                    && (keywords::is_identifier(s) || keywords::is_greek_command(s)) =>
            {
                Ok(CoreNode::leaf(Kind::Variable, s.clone()))
            }
            Self::Constant(s) => Ok(CoreNode::leaf(
                Kind::Constant,
                keywords::constant_value(s).ok_or_else(invalid)?,
            )),
            Self::Call { name, args } if args.len() <= *budget && valid_call(name, args.len()) => {
                let children = args
                    .iter()
                    .map(|n| n.lower(depth + 1, budget))
                    .collect::<Result<Vec<_>, _>>()?;
                if name == "group" {
                    return Ok(CoreNode::branch(Kind::Bracket, children));
                }
                grammar::call(name, children, 0)
            }
            Self::Row(nodes) if !nodes.is_empty() && nodes.len() <= 128 => {
                let mut items = Vec::new();
                for n in nodes {
                    if let Self::Sign(s) = n {
                        if infix::precedence(s).is_none() {
                            return Err(invalid());
                        }
                        items.push(infix::Item::Sign(s.clone()));
                    } else {
                        grammar::push_node(&mut items, n.lower(depth + 1, budget)?);
                    }
                }
                let node = infix::items_to_node(items)?;
                check_depth(&node, 0)?;
                Ok(node)
            }
            _ => Err(invalid()),
        }
    }
}

fn check_depth(node: &CoreNode, depth: usize) -> Result<(), ParseError> {
    infix::check_depth(depth)?;
    node.children
        .iter()
        .try_for_each(|n| check_depth(n, depth + 1))
}
