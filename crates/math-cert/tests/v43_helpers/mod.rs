#![allow(dead_code)]
use math_cert::{
    BaseSet, Budget, CERT_VERSION, CertBound, CertError, CertExpr, CertInterval, CertRat,
    CertificateEnvelope, Claim, Completeness, Conclusion, MvTerm, RootFactor, SosTerm, Verdict,
    Witness, verify_certificate, verify_certificate_json,
};

pub fn q(n: i64, d: i64) -> CertRat {
    CertRat::new(n, d)
}

pub fn r(n: i64) -> CertRat {
    CertRat::from_int(n)
}

pub fn poly(cs: &[i64]) -> Vec<CertRat> {
    cs.iter().map(|&c| r(c)).collect()
}

pub fn rf(root: CertRat, multiplicity: u32) -> RootFactor {
    RootFactor { root, multiplicity }
}

pub fn sos(coeff: CertRat, p: Vec<CertRat>) -> SosTerm {
    SosTerm { coeff, poly: p }
}

pub fn iv(lo: Option<CertRat>, lo_c: bool, hi: Option<CertRat>, hi_c: bool) -> CertInterval {
    CertInterval {
        lower: CertBound {
            value: lo,
            closed: lo_c,
        },
        upper: CertBound {
            value: hi,
            closed: hi_c,
        },
    }
}

pub fn mv(c: i64, exps: &[u32]) -> MvTerm {
    MvTerm {
        coeff: r(c),
        exps: exps.to_vec(),
    }
}

pub fn env(
    base_set: BaseSet,
    completeness: Completeness,
    problem: CertExpr,
    conclusion: Conclusion,
    witness: Witness,
) -> CertificateEnvelope {
    CertificateEnvelope {
        version: CERT_VERSION,
        claim: Claim {
            problem,
            targets: Vec::new(),
            base_set,
            domain_restrictions: Vec::new(),
            assumptions: Vec::new(),
            conclusion,
            completeness,
        },
        witness,
    }
}

pub fn ok_json(e: &CertificateEnvelope) -> Result<Verdict, CertError> {
    let json =
        serde_json::to_string(e).map_err(|_| CertError::MalformedEnvelope("serialize_failed"))?;
    verify_certificate_json(&json, &e.claim, &Budget::default())
}

pub fn check(e: &CertificateEnvelope) -> Result<Verdict, CertError> {
    verify_certificate(e, &e.claim, &Budget::default())
}
