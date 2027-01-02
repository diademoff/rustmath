//! Handles are process-local. A snapshot shares immutable graphs and a
//! resource account with every fork, even after its parent is closed.

use crate::tools::{field, read};
use rustmath::{Budget, Error, Interpretation, Limits, Profile, Result, Session, Timing, latex};
use serde_json::{Value, json};
use std::collections::BTreeMap;
use std::sync::{Arc, Mutex};

pub(crate) const MAX_HANDLES: usize = 64;
pub(crate) const MAX_CALLS: usize = 512;
pub(crate) const MAX_WORK: u64 = 40_000_000;
const STORED_BYTES: usize = 32 * 1024 * 1024;

#[derive(Clone, Debug)]
struct Handle {
    family: String,
    context: Session,
    revision: u64,
    snapshot: bool,
    size: usize,
}

#[derive(Clone, Debug, Default)]
struct Account {
    calls: usize,
    work: u64,
}

#[derive(Clone, Debug, Default)]
pub(crate) struct Sessions {
    records: BTreeMap<String, Handle>,
    // Context changes are provisional until the response commits. Charges
    // are irrevocable across every clone, including aborted transactions.
    accounts: BTreeMap<String, Arc<Mutex<Account>>>,
}

fn base(args: &Value) -> Result<Session> {
    let mode = match args
        .get("interpretation")
        .and_then(Value::as_str)
        .unwrap_or("school")
    {
        "school" => Interpretation::School,
        "programmable" => Interpretation::Programmable,
        _ => return Err(Error::Invalid("unknown interpretation")),
    };
    Ok(Session::new(mode, Profile::Interactive))
}

fn extend(
    mut session: Session,
    args: &Value,
    replay: bool,
    bind_variable: bool,
    b: &mut Budget,
) -> Result<Session> {
    if bind_variable && let Some(target) = args.get("variable").and_then(Value::as_str) {
        if session.variable().is_some() {
            return Err(Error::Invalid("session target already set"));
        }
        session = session.for_variable(target, b)?;
    }
    let inputs: Vec<String> = read(args, "assumptions")?.unwrap_or_default();
    for x in inputs {
        session = if replay {
            session.assuming_claim(&x, b)?
        } else {
            session.assuming(&x, b)?
        };
    }
    Ok(session)
}

fn describe(id: &str, h: &Handle, b: &mut Budget) -> Result<Value> {
    let ctx = h.context.context();
    let mode = match ctx.mode() {
        Interpretation::School => "school",
        Interpretation::Programmable => "programmable",
    };
    let assumptions = ctx
        .assumptions()
        .iter()
        .map(|a| latex(a, b))
        .collect::<std::result::Result<Vec<_>, _>>()?;
    let definitions: Vec<_> = h
        .context
        .definitions(b)?
        .into_iter()
        .map(|(signature, body, timing)| {
            let timing = match timing {
                Timing::Captured => "captured",
                Timing::Delayed => "delayed",
            };
            json!({"signature":signature,"body":body,"timing":timing})
        })
        .collect();
    let key = if h.snapshot { "snapshot" } else { "session" };
    Ok(
        json!({"status":"ok",(key):id,"interpretation":mode,"variable":h.context.variable_latex(b)?,
        "assumptions":assumptions,"definitions":definitions,"revision":h.revision}),
    )
}

impl Sessions {
    fn get(&self, key: &str, snapshot: bool) -> Result<&Handle> {
        self.records
            .get(key)
            .filter(|r| r.snapshot == snapshot)
            .ok_or(Error::Invalid(
                "unknown or closed handle, open a new session",
            ))
    }

    pub fn scope(
        &self,
        args: &Value,
        replay: bool,
        bind_variable: bool,
        b: &mut Budget,
    ) -> Result<Session> {
        let session = if let Some(id) = args.get("session").and_then(Value::as_str) {
            if args.get("interpretation").is_some() {
                return Err(Error::Invalid("use the session interpretation"));
            }
            self.get(id, false)?.context.clone()
        } else {
            base(args)?
        };
        extend(session, args, replay, bind_variable, b)
    }

    /// Keep a family-wide budget. Restoring a snapshot never restores fuel.
    pub fn limit(
        &mut self,
        args: &Value,
        limits: &mut Limits,
        closing: bool,
    ) -> Result<Option<String>> {
        let Some(id) = args
            .get("session")
            .or_else(|| args.get("snapshot"))
            .and_then(Value::as_str)
        else {
            if args.get("if_revision").is_some() {
                return Err(Error::Invalid("if_revision requires a handle"));
            }
            return Ok(None);
        };
        let record = self
            .records
            .get(id)
            .ok_or(Error::Invalid("unknown or closed handle"))?;
        if args["if_revision"]
            .as_u64()
            .is_some_and(|r| r != record.revision)
        {
            return Err(Error::Invalid("stale handle revision"));
        }
        if closing {
            return Ok(None);
        }
        let mut account = self
            .accounts
            .get(&record.family)
            .ok_or(Error::Invariant("missing account"))?
            .lock()
            .map_err(|_| Error::Invariant("unavailable resource account"))?;
        if account.calls >= MAX_CALLS || account.work >= MAX_WORK {
            return Err(Error::Invalid(
                "session budget exhausted, close unused handles",
            ));
        }
        account.calls += 1;
        limits.operations = limits.operations.min(MAX_WORK - account.work);
        Ok(Some(record.family.clone()))
    }
    pub fn charge(&self, family: Option<&str>, b: &Budget) -> Result<()> {
        if let Some(id) = family {
            let mut acct = self
                .accounts
                .get(id)
                .ok_or(Error::Invariant("missing account"))?
                .lock()
                .map_err(|_| Error::Invariant("unavailable resource account"))?;
            acct.work = acct.work.saturating_add(b.usage().operations);
        }
        Ok(())
    }

    fn store(&mut self, id: Option<&str>, mut item: Handle, b: &mut Budget) -> Result<Value> {
        if self.records.len() >= MAX_HANDLES && id.is_none() {
            return Err(Error::Invalid(
                "handle limit reached, close a session or snapshot",
            ));
        }
        let existing = self
            .records
            .iter()
            .filter(|(k, _)| Some(k.as_str()) != id)
            .fold(0usize, |s, (_, v)| s.saturating_add(v.size));
        if existing.saturating_add(item.size) > STORED_BYTES {
            return Err(Error::Invalid(
                "session storage limit reached, close unused handles",
            ));
        }
        let key = if let Some(name) = id {
            item.revision = self.get(name, false)?.revision.saturating_add(1);
            name.to_string()
        } else {
            let mut random = [0u8; 16];
            getrandom::fill(&mut random)
                .map_err(|_| Error::Invariant("could not allocate handle"))?;
            let key = format!("{:032x}", u128::from_be_bytes(random));
            if self.records.contains_key(&key) || self.accounts.contains_key(&key) {
                return Err(Error::Invariant("handle collision"));
            }
            key
        };
        if item.family.is_empty() {
            item.family = key.clone()
        }
        let response = describe(&key, &item, b)?;
        self.accounts.entry(item.family.clone()).or_default();
        self.records.insert(key, item);
        Ok(response)
    }

    fn define(&mut self, id: &str, args: &Value, b: &mut Budget) -> Result<Value> {
        let mut h = self.get(id, false)?.clone();
        let timing = match args.get("timing").and_then(Value::as_str) {
            None | Some("captured") => Timing::Captured,
            Some("delayed") => Timing::Delayed,
            _ => return Err(Error::Invalid("expected captured or delayed timing")),
        };
        h.context = h
            .context
            .define(field(args, "signature")?, field(args, "body")?, timing, b)?;
        h.size = h.size.saturating_add(b.usage().bytes);
        self.store(Some(id), h, b)
    }

    pub fn action(&mut self, args: &Value, b: &mut Budget) -> Result<Value> {
        let action = field(args, "action")?;
        let target = args.get("session").and_then(Value::as_str);
        let source = args.get("snapshot").and_then(Value::as_str);
        validate_action(action, args)?;
        match (action, target, source) {
            ("open", None, None) => {
                let context = self.scope(args, false, true, b)?;
                let item = Handle {
                    family: String::new(),
                    revision: 0,
                    context,
                    snapshot: false,
                    size: b.usage().bytes,
                };
                self.store(None, item, b)
            }
            ("define", Some(id), None) => self.define(id, args, b),
            ("assume", Some(id), None) => {
                if !args["assumptions"]
                    .as_array()
                    .is_some_and(|x| !x.is_empty())
                {
                    return Err(Error::Invalid("expected at least one assumption"));
                }
                let mut h = self.get(id, false)?.clone();
                h.context = extend(h.context, args, false, true, b)?;
                h.size = h.size.saturating_add(b.usage().bytes);
                self.store(Some(id), h, b)
            }
            ("inspect", Some(id), None) => describe(id, self.get(id, false)?, b),
            ("inspect", None, Some(id)) => describe(id, self.get(id, true)?, b),
            ("snapshot" | "fork", Some(id), None) | ("fork", None, Some(id)) => {
                let mut h = self.get(id, source.is_some())?.clone();
                h.snapshot = action == "snapshot";
                self.store(None, h, b)
            }
            ("restore", Some(id), Some(snap)) => {
                let mut h = self.get(snap, true)?.clone();
                if self.get(id, false)?.family != h.family {
                    return Err(Error::Invalid(
                        "the snapshot belongs to a different session family",
                    ));
                }
                h.snapshot = false;
                self.store(Some(id), h, b)
            }
            ("close", Some(id), None) | ("close", None, Some(id)) => {
                let family = self.get(id, source.is_some())?.family.clone();
                self.records.remove(id);
                if !self.records.values().any(|e| e.family == family) {
                    self.accounts.remove(&family);
                }
                Ok(json!({"status":"ok","closed":true}))
            }
            _ => Err(Error::Invalid("invalid action or incompatible handles")),
        }
    }
}

fn validate_action(action: &str, args: &Value) -> Result<()> {
    if action != "define"
        && ["signature", "body", "timing"]
            .iter()
            .any(|k| args.get(k).is_some())
    {
        return Err(Error::Invalid(
            "definition fields require the define action",
        ));
    }
    if action != "open" && (args.get("interpretation").is_some() || args.get("variable").is_some())
    {
        return Err(Error::Invalid(
            "set interpretation and variable when opening a session",
        ));
    }
    if !matches!(action, "open" | "assume") && args.get("assumptions").is_some() {
        return Err(Error::Invalid("supply assumptions with open or assume"));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use rustmath::Cancellation;

    #[test]
    fn discarded_candidate_keeps_charges_but_loses_context_edits() -> Result<()> {
        let mut sessions = Sessions::default();
        let mut b = Budget::new(Limits::INTERACTIVE);
        let opened = sessions.action(&json!({"action":"open"}), &mut b)?;
        let key = field(&opened, "session")?;
        let change = json!({"session":key,"action":"assume","assumptions":["x>0"]});
        let mut provisional = sessions.clone();
        let mut limits = Limits::INTERACTIVE;
        let family = provisional.limit(&change, &mut limits, false)?;
        let token = Cancellation::default();
        let mut call = Budget::with_cancellation(limits, token.clone());
        provisional.action(&change, &mut call)?;
        token.cancel();
        assert!(call.check().is_err());
        provisional.charge(family.as_deref(), &call)?;
        drop(provisional);
        let current = sessions.action(&json!({"session":key,"action":"inspect"}), &mut b)?;
        assert_eq!(current["assumptions"], json!([]));
        let account = sessions.accounts[key]
            .lock()
            .map_err(|_| Error::Invariant("account"))?;
        assert_eq!(account.calls, 1);
        assert!(account.work > 0);
        assert_eq!(account.work, call.usage().operations);
        Ok(())
    }

    #[test]
    fn repeated_rollbacks_cannot_replenish_calls() -> Result<()> {
        let mut sessions = Sessions::default();
        let mut b = Budget::new(Limits::INTERACTIVE);
        let opened = sessions.action(&json!({"action":"open"}), &mut b)?;
        let key = field(&opened, "session")?;
        let inspect = json!({"session":key,"action":"inspect"});
        for _ in 0..MAX_CALLS {
            let mut limits = Limits::INTERACTIVE;
            sessions.clone().limit(&inspect, &mut limits, false)?;
        }
        let mut limits = Limits::INTERACTIVE;
        assert!(sessions.limit(&inspect, &mut limits, false).is_err());
        let close = json!({"session":key,"action":"close"});
        sessions.limit(&close, &mut limits, true)?;
        sessions.action(&close, &mut b)?;
        assert!(sessions.accounts.is_empty());
        Ok(())
    }
}
