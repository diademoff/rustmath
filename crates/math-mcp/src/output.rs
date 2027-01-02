//! Presentation uses only native results. Failing a rule and refuting a
//! mathematical statement are different outcomes.

use crate::tools::read;
mod review;
use rustmath::{
    Budget, Checked, CheckedParametric, CheckedSection, Computation, Error, Evaluation, ExactReal,
    Goal, Result, SectionOutcome, SectionTask, Status, latex,
};
use serde::Deserialize;
use serde_json::{Value, json};

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq, Deserialize)]
#[serde(rename_all = "snake_case")]
enum Detail {
    Minimal,
    #[default]
    Standard,
    Detailed,
    Proof,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq, Deserialize)]
#[serde(rename_all = "snake_case")]
enum Part {
    Cells,
    SolutionPoints,
    Certificate,
    Derivation,
    Usage,
    Steps,
    Obligations,
}

pub(crate) struct View {
    detail: Detail,
    include: Vec<Part>,
}

impl View {
    pub fn from(args: &Value) -> Result<Self> {
        Ok(Self {
            detail: read(args, "detail")?.unwrap_or_default(),
            include: read(args, "include")?.unwrap_or_default(),
        })
    }

    fn show(&self, item: Part) -> bool {
        self.include.contains(&item)
            || match item {
                Part::Certificate => {
                    self.detail == Detail::Proof && !self.include.contains(&Part::Derivation)
                }
                Part::Derivation => false,
                Part::Cells => false,
                _ => matches!(self.detail, Detail::Detailed | Detail::Proof),
            }
    }

    pub fn usage(&self, result: &mut Value, b: &Budget) {
        if self.show(Part::Usage) {
            let u = b.usage();
            result["usage"] = json!({"input_bytes":u.input_bytes,"output_bytes":u.output_bytes,
                "allocated_bytes_estimate":u.bytes,"operations":u.operations,"nodes":u.nodes,
                "max_depth":u.max_depth,"max_bits":u.max_bits});
        }
    }

    pub fn evaluate(&self, evaluation: &Evaluation, b: &mut Budget) -> Result<Value> {
        let x = &evaluation.expansion;
        let mut expansion = json!({
            "certified":false,"expression":latex(&x.expression, b)?,
            "contains_function":x.contains_function,"rewrites":x.rewrites
        });
        if self.detail != Detail::Minimal {
            expansion["input"] = json!(latex(&x.original, b)?);
            expansion["bindings"] = json!(x.bindings);
        }
        if x.rewrites > 0 {
            expansion["rule_status"] = json!("not_checked");
        }
        if x.contains_function {
            expansion["note"] = json!("Function previews depend on their original environment");
        }
        Ok(
            json!({"status":"ok","expansion":expansion,"result":self.computation(&evaluation.result,b)?}),
        )
    }

    fn computation(&self, result: &Computation, b: &mut Budget) -> Result<Value> {
        let (kind, mut data) = match result {
            Computation::Scalar(proof) => ("scalar", self.rewrite(proof, b)?),
            Computation::Signs(proof) => ("signs", self.checked(proof)),
            Computation::Predicate(proof) => ("predicate", self.checked(proof)),
            Computation::List(items) => {
                let values: Vec<_> = items
                    .iter()
                    .map(|x| self.computation(x, b))
                    .collect::<Result<_>>()?;
                return Ok(json!({"kind":"list","items":values,"domain_policy":"intersection"}));
            }
            Computation::Symbolic(value) => {
                return Ok(json!({"kind":"symbolic","status":"not_checked","value":value}));
            }
        };
        data["kind"] = json!(kind);
        Ok(data)
    }

    pub fn bound<S: serde::Serialize, C: serde::Serialize, E: serde::Serialize>(
        &self,
        c: &rustmath::Replayed<S, C, E>,
        b: &mut Budget,
    ) -> Result<Value> {
        let mut v = json!(c.conclusion());
        v["claim"] = json!(c.statement());
        if self.show(Part::Certificate) {
            let text = c.export(b)?;
            let len = v["claim"].to_string().len().saturating_add(text.len());
            if len > b.limits().input_bytes {
                return Err(Error::Resource(rustmath::Resource::Input));
            }
            v["certificate"] = json!(c.certificate());
        }
        Ok(v)
    }

    pub fn analysis(&self, c: &rustmath::CheckedAnalysis, b: &mut Budget) -> Result<Value> {
        let mut v = self.bound(c, b)?;
        if self.show(Part::Cells) {
            let evidence = c.certificate();
            v["cells"] = json!(evidence.report.cells);
            v["points"] = json!(evidence.witness.points);
            v["extension"] = json!(evidence.report.extension);
        }
        Ok(v)
    }

    pub fn parametric(&self, c: &CheckedParametric, b: &mut Budget) -> Result<Value> {
        let mut v = self.bound(c, b)?;
        if self.show(Part::Cells) {
            v["points"] = json!(c.certificate().witness.parameter_line.points);
        }
        Ok(v)
    }

    pub fn section(&self, c: &CheckedSection, b: &mut Budget) -> Result<Value> {
        fn point(xs: Vec<ExactReal>, b: &mut Budget) -> Result<Vec<String>> {
            xs.iter().map(|x| x.latex(b)).collect()
        }
        fn points(xs: Option<Vec<Vec<ExactReal>>>, b: &mut Budget) -> Result<Value> {
            let data = xs
                .map(|set| {
                    set.into_iter()
                        .map(|p| point(p, b))
                        .collect::<Result<Vec<_>>>()
                })
                .transpose()?;
            Ok(json!(data))
        }
        let mut v = self.bound(c, b)?;
        if let Some(p) = c.counterexample_point(b)? {
            v["counterexample"]["coordinates"] = json!(point(p, b)?);
        }
        if self.show(Part::Cells) {
            let charts = c.conclusion().charts();
            for (i, chart) in charts.iter().enumerate() {
                let (grid, _) = c
                    .certificate()
                    .chart(i)
                    .ok_or(Error::Invariant("no section grid"))?;
                let data = if charts.len() == 1 {
                    &mut v
                } else {
                    &mut v["charts"][i]
                };
                data["points"] = json!(grid.points);
                data["cells"] = match chart.outcome() {
                    SectionOutcome::Real(r) => json!(r.cells),
                    SectionOutcome::Bounds(r) => json!(r.cells),
                };
            }
        }
        if self.show(Part::SolutionPoints) && c.conclusion().status() == Status::Certified {
            match c.statement().goal {
                SectionTask::Real { goal: Goal::Solve } => {
                    v["solution_points"] = points(c.finite_solutions(b)?, b)?
                }
                SectionTask::Bounds => {
                    v["minimizer_points"] = points(c.finite_minimizers(b)?, b)?;
                    v["maximizer_points"] = points(c.finite_maximizers(b)?, b)?;
                }
                _ => {}
            }
        }
        Ok(v)
    }

    pub fn solved(&self, c: &Checked, b: &mut Budget) -> Result<Value> {
        let mut v = self.checked(c);
        if self.show(Part::SolutionPoints) && c.conclusion().status == Status::Certified {
            v["solution_points"] = json!(c.solution_points(b)?);
        }
        Ok(v)
    }

    pub fn checked(&self, c: &Checked) -> Value {
        let mut v = json!(c.conclusion());
        v["claim"] = json!(c.statement());
        if self.detail == Detail::Minimal {
            for (key, value) in [("right_domain", "domain"), ("right_solutions", "solutions")] {
                if v[key] == v[value]
                    && let Some(map) = v.as_object_mut()
                {
                    map.remove(key);
                }
            }
        }
        if self.show(Part::Cells) {
            v["cells"] = json!(c.certificate().report.cells);
            v["points"] = json!(c.certificate().witness.points);
        }
        if self.show(Part::Certificate) {
            v["certificate"] = json!(c.certificate())
        }
        v
    }
}

pub(crate) fn wrap(result: Result<Value>) -> Value {
    let (error, content) = match result {
        Ok(data) => (false, data),
        Err(e) => {
            let mut out = json!({"status":"unknown","code":e.code(),"message":e.to_string()});
            if let Error::Parse(d) = e {
                out["span"] = json!({"start":d.span.start,"end":d.span.end,"unit":"utf8_byte"});
            }
            (true, out)
        }
    };
    let Some(text) = crate::wire::text(&content) else {
        return json!({"isError":true,"content":[{"type":"text","text":"Response too large. Request fewer details"}],
            "structuredContent":{"status":"unknown","code":"response_limit"}});
    };
    json!({"isError":error,"content":[{"type":"text","text":text}],"structuredContent":content})
}
