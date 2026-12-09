//! External JSONL benchmark loader for differential SymPy evaluation.

use std::borrow::Cow;
use std::fs::File;
use std::io::{BufRead, BufReader};
use std::path::Path;

use serde::Deserialize;

use crate::gap_gen::GeneratedGapCase;

fn default_tier() -> u8 {
    3
}

fn default_topic() -> String {
    "external".to_owned()
}

fn default_pattern() -> String {
    "external".to_owned()
}

#[derive(Debug, Deserialize)]
struct ExternalCaseRecord {
    id: String,
    #[serde(default = "default_tier")]
    tier: u8,
    #[serde(default = "default_topic")]
    topic: String,
    #[serde(default)]
    subtopic: String,
    #[serde(default = "default_pattern")]
    pattern: String,
    input: String,
    #[serde(default)]
    target_var: Option<String>,
    #[serde(default)]
    system_vars: Option<Vec<String>>,
    #[serde(default)]
    allow_complex: bool,
    #[serde(default)]
    area_mode: bool,
    #[serde(default)]
    method: Option<String>,
}

/// Loads normalized external benchmark cases from a JSONL file.
///
/// Blank lines and lines starting with `#` are ignored. Optional `tier`,
/// `topic`, and `limit` filters are applied in file order.
///
/// # Errors
///
/// Returns a human-readable error if the file cannot be read or any non-empty
/// line fails JSON decoding or misses required fields.
pub fn load_external_jsonl(
    path: &Path,
    tier_filter: Option<u8>,
    topic_filter: Option<&str>,
    limit: Option<usize>,
) -> Result<Vec<GeneratedGapCase>, String> {
    let file = File::open(path).map_err(|err| format!("cannot open {}: {err}", path.display()))?;
    let reader = BufReader::new(file);
    let mut cases = Vec::new();
    for (idx, line) in reader.lines().enumerate() {
        let raw = line.map_err(|err| format!("read error at line {}: {err}", idx + 1))?;
        let trimmed = raw.trim();
        if trimmed.is_empty() || trimmed.starts_with('#') {
            continue;
        }
        let rec: ExternalCaseRecord = serde_json::from_str(trimmed)
            .map_err(|err| format!("invalid JSONL at line {}: {err}", idx + 1))?;
        if let Some(case) = into_case(rec, idx + 1, tier_filter, topic_filter)? {
            cases.push(case);
            if limit.is_some_and(|cap| cases.len() >= cap) {
                break;
            }
        }
    }
    Ok(cases)
}

fn into_case(
    rec: ExternalCaseRecord,
    line_no: usize,
    tier_filter: Option<u8>,
    topic_filter: Option<&str>,
) -> Result<Option<GeneratedGapCase>, String> {
    if rec.id.trim().is_empty() || rec.input.trim().is_empty() {
        return Err(format!("line {line_no}: id and input must be non-empty"));
    }
    if !(1..=4).contains(&rec.tier) {
        return Err(format!(
            "line {line_no}: tier {} must be in 1..=4",
            rec.tier
        ));
    }
    if tier_filter.is_some_and(|want| rec.tier != want) {
        return Ok(None);
    }
    if topic_filter.is_some_and(|want| rec.topic != want) {
        return Ok(None);
    }
    Ok(Some(GeneratedGapCase {
        id: rec.id,
        tier: rec.tier,
        topic: Cow::Owned(rec.topic),
        subtopic: Cow::Owned(rec.subtopic),
        pattern: Cow::Owned(rec.pattern),
        input: rec.input,
        target_var: rec.target_var,
        system_vars: rec.system_vars,
        allow_complex: rec.allow_complex,
        area_mode: rec.area_mode,
        method: rec.method,
    }))
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used)]
mod tests {
    use std::env;
    use std::fs;
    use std::time::{SystemTime, UNIX_EPOCH};

    use super::load_external_jsonl;

    fn temp_jsonl(name: &str, body: &str) -> std::path::PathBuf {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let path = env::temp_dir().join(format!("rustmath_{name}_{nanos}.jsonl"));
        fs::write(&path, body).unwrap();
        path
    }

    #[test]
    fn loads_and_filters_jsonl() {
        let path = temp_jsonl(
            "ext_ok",
            concat!(
                "# comment\n",
                "{\"id\":\"c1\",\"tier\":3,\"topic\":\"integrals\",\"subtopic\":\"m3.int\",\"pattern\":\"rubi\",\"input\":\"{integral({x},{x})}\"}\n",
                "{\"id\":\"c2\",\"tier\":4,\"topic\":\"ode\",\"input\":\"{y'=y}\"}\n",
                "{\"id\":\"c3\",\"tier\":3,\"topic\":\"integrals\",\"input\":\"{integral({sin({x})},{x})}\"}\n"
            ),
        );
        let all = load_external_jsonl(&path, None, None, None).unwrap();
        assert_eq!(all.len(), 3);
        assert_eq!(all[1].pattern, "external");

        let filtered = load_external_jsonl(&path, Some(3), Some("integrals"), Some(1)).unwrap();
        assert_eq!(filtered.len(), 1);
        assert_eq!(filtered[0].id, "c1");

        let _ = fs::remove_file(path);
    }

    #[test]
    fn rejects_empty_input() {
        let path = temp_jsonl("ext_bad", "{\"id\":\"c1\",\"input\":\"   \"}\n");
        assert!(load_external_jsonl(&path, None, None, None).is_err());
        let _ = fs::remove_file(path);
    }
}
