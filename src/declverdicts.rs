//! Declaration verdicts: a key for each declaration, the set of declarations that a run accepted, and the comparison
//! that shadow mode prints. Nothing here changes a verdict: `ExportFile::check_declar` decides that, as before.
//!
//! The keys hold what a check of the declaration reads:
//!
//!   content(d)  every field of the declaration, where each name, level and expression is replaced by its own
//!               content digest, so the export's numbering does not enter the key.
//!   sc(d)       the signature closure: a theorem's or an opaque's type, a definition's type and value, and sc of
//!               every constant that those use. A check may unfold a definition, so a definition's value is part
//!               of its signature.
//!   env         the digests of the constants that the kernel looks up by name (PRIMS), which a declaration's own
//!               syntax does not have to name.
//!   key_a(d)    H(env, content(d), key_a of every constant that d uses): the full closure.
//!   key_b(d)    H(env, content(d), sc of every constant that d uses): a changed proof of a theorem that d uses
//!               does not change it.
//!
//! A record holds key_b and the key_a of each theorem whose proof the check of d unfolded (`unfolds`, filled by the
//! hook in `TypeChecker::unfold_def`). A record applies to a declaration of another export when key_b is equal and
//! each of those theorems has the same key_a there.
//!
//! An inductive type, its constructors and its recursors are separate declarations in nanoda, and nanoda checks
//! each of them; they are separate records here. The whole-export work (the parse, the axiom audit, the recursor
//! and constructor tests in `check_declar_once`) always runs.
use crate::env::{Declar, ReducibilityHint};
use crate::expr::{Expr, FVarId};
use crate::level::Level;
use crate::name::Name;
use crate::util::{ExportFile, FxHashMap, NamePtr, new_fx_hash_map};
use std::collections::HashMap;
use std::sync::Mutex;

// ------------------------------------------------------------------ SHA-256 (no crates)

const K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5, 0xd807aa98,
    0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786,
    0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8,
    0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13,
    0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819,
    0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a,
    0x5b9cca4f, 0x682e6ff3, 0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
    0xc67178f2,
];

struct Sha256 {
    h: [u32; 8],
    buf: [u8; 64],
    n: usize,
    len: u64,
}

impl Sha256 {
    fn new() -> Self {
        Sha256 {
            h: [
                0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
            ],
            buf: [0u8; 64],
            n: 0,
            len: 0,
        }
    }

    fn block(&mut self) {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([self.buf[4 * i], self.buf[4 * i + 1], self.buf[4 * i + 2], self.buf[4 * i + 3]]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }
        let (mut a, mut b, mut c, mut d) = (self.h[0], self.h[1], self.h[2], self.h[3]);
        let (mut e, mut f, mut g, mut hh) = (self.h[4], self.h[5], self.h[6], self.h[7]);
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = hh
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }
        for (i, v) in [a, b, c, d, e, f, g, hh].iter().enumerate() {
            self.h[i] = self.h[i].wrapping_add(*v);
        }
    }

    fn write(&mut self, mut s: &[u8]) {
        self.len = self.len.wrapping_add(s.len() as u64);
        while !s.is_empty() {
            let take = core::cmp::min(64 - self.n, s.len());
            self.buf[self.n..self.n + take].copy_from_slice(&s[..take]);
            self.n += take;
            s = &s[take..];
            if self.n == 64 {
                self.block();
                self.n = 0;
            }
        }
    }

    fn finish(mut self) -> [u8; 32] {
        let bits = self.len.wrapping_mul(8);
        self.write(&[0x80]);
        while self.n != 56 {
            self.write(&[0]);
        }
        let b = bits.to_be_bytes();
        self.write(&b);
        let mut out = [0u8; 32];
        for i in 0..8 {
            out[4 * i..4 * i + 4].copy_from_slice(&self.h[i].to_be_bytes());
        }
        out
    }
}

/// A key or a content digest: a whole SHA-256 (32 bytes). Since cd52ea5 no key is shortened.
pub type Dig = [u8; 32];

pub struct Hasher(Sha256);

impl Hasher {
    fn new(tag: &[u8]) -> Self {
        let mut s = Sha256::new();
        s.write(&[tag.len() as u8]);
        s.write(tag);
        Hasher(s)
    }

    fn num(&mut self, n: u64) -> &mut Self {
        self.0.write(&n.to_be_bytes());
        self
    }

    fn bytes(&mut self, b: &[u8]) -> &mut Self {
        self.num(b.len() as u64);
        self.0.write(b);
        self
    }

    fn dig(&mut self, d: &Dig) -> &mut Self {
        self.0.write(d);
        self
    }

    fn out(self) -> Dig {
        let full = self.0.finish();
        let mut d = [0u8; 32];
        d.copy_from_slice(&full[..32]);
        d
    }
}

pub fn hex(d: &Dig) -> String {
    let mut s = String::with_capacity(64);
    for b in d {
        s.push_str(&format!("{:02x}", b));
    }
    s
}

fn unhex(s: &str) -> Option<Dig> {
    if s.len() != 64 {
        return None;
    }
    let mut d = [0u8; 32];
    for i in 0..32 {
        d[i] = u8::from_str_radix(&s[2 * i..2 * i + 2], 16).ok()?;
    }
    Some(d)
}

// ------------------------------------------------------------------ the constants the kernel looks up by name

/// Lean r24 2a14131a: src/kernel/type_checker.cpp:1442-1493, src/kernel/inductive.cpp:1378-1389,
/// src/kernel/quot.cpp:41,85,107-113. nanoda reads the same constants through its name cache (util.rs:225) and
/// its Nat and String extensions (util.rs:1232-1234).
pub const PRIMS: &[&str] = &[
    "Bool", "Bool.true", "Bool.false", "eagerReduce", "Nat", "Nat.zero", "Nat.succ", "Nat.add", "Nat.sub",
    "Nat.mul", "Nat.pow", "Nat.gcd", "Nat.div", "Nat.mod", "Nat.beq", "Nat.ble", "Nat.land", "Nat.lor", "Nat.xor",
    "Nat.shiftLeft", "Nat.shiftRight", "String", "String.ofList", "Char", "Char.ofNat", "List", "List.nil",
    "List.cons", "HAdd.hAdd", "HSub.hSub", "HMul.hMul", "HDiv.hDiv", "HMod.hMod", "HPow.hPow", "instHAdd",
    "instAddNat", "instHSub", "instSubNat", "instHMul", "instMulNat", "instHDiv", "Nat.instDiv", "instHMod",
    "Nat.instMod", "instHPow", "instPowNat", "instNatPowNat", "Decidable.decide", "Nat.decEq",
    "instDecidableEqNat", "Nat.decLe", "Nat.decLt", "instDecidableEqFin", "BitVec.decEq",
    "instDecidableEqBitVec", "Fin", "BitVec", "Eq", "Quot", "Quot.mk", "Quot.lift", "Quot.ind", "Quot.sound",
];

// ------------------------------------------------------------------ the keys of one export

pub struct Keys {
    /// one entry per declaration, in the order of `ExportFile::declars`
    pub key_a: Vec<Dig>,
    pub key_b: Vec<Dig>,
    pub names: Vec<String>,
    pub by_name: HashMap<String, usize>,
    pub env_fp: Dig,
    pub prims_absent: Vec<&'static str>,
    /// inductive blocks of more than one declaration, each one unit
    pub blocks: usize,
    /// declarations with a dependency at or after their unit's position, and their dependents: checked again
    pub poisoned: usize,
    pub seconds: f64,
    /// DECLVERDICTS_TRACE only: what each key hashes, for the read trace's assertion (`Graph`)
    pub graph: Option<Graph>,
}

/// What the keys hash, kept for the read trace (DECLVERDICTS_TRACE): for each declaration, the parts (`PART_*`) that
/// its content digest and its signature digest hash, set at the hash calls themselves; the dependencies after the
/// block merge; each declaration's unit (the first member of its block, or itself); the primitives found.
pub struct Graph {
    pub content_parts: Vec<u8>,
    pub sig_parts: Vec<u8>,
    pub deps: Vec<Vec<u32>>,
    pub sig_deps: Vec<Vec<u32>>,
    pub unit: Vec<u32>,
    pub prims: Vec<u32>,
    pub poisoned: Vec<bool>,
    pub skippable: Vec<bool>,
    pub theorem: Vec<bool>,
}

struct Build<'a, 'p> {
    e: &'a ExportFile<'p>,
    nd: Vec<Dig>,
    ld: Vec<Dig>,
    ed: Vec<Dig>,
}

/// The names that the expressions at `roots` and below name through `const` and `proj`, and the types behind their
/// literals, into `out`: a walk over the DAG, each node once per `gen` (`stamp`: one u32 per
/// expression, reused by every declaration). A list per expression would hold tens of GiB on a large export.
fn walk_refs(e: &ExportFile<'_>, root: usize, stamp: &mut [u32], gen: u32, stack: &mut Vec<usize>, out: &mut Vec<u32>) {
    stack.push(root);
    while let Some(i) = stack.pop() {
        if stamp[i] == gen {
            continue;
        }
        stamp[i] = gen;
        match e.dag.exprs.get_index(i).copied().unwrap() {
            Expr::Var { .. } | Expr::Sort { .. } => {}
            Expr::Const { name, .. } => out.push(name.idx() as u32),
            Expr::App { fun, arg, .. } => {
                stack.push(fun.idx());
                stack.push(arg.idx());
            }
            Expr::Pi { binder_type, body, .. } | Expr::Lambda { binder_type, body, .. } => {
                stack.push(binder_type.idx());
                stack.push(body.idx());
            }
            Expr::Let { binder_type, val, body, .. } => {
                stack.push(binder_type.idx());
                stack.push(val.idx());
                stack.push(body.idx());
            }
            Expr::Proj { ty_name, structure, .. } => {
                out.push(ty_name.idx() as u32);
                stack.push(structure.idx());
            }
            Expr::NatLit { .. } => {
                let nc = &e.name_cache;
                for nm in [nc.nat, nc.nat_zero, nc.nat_succ].into_iter().flatten() {
                    out.push(nm.idx() as u32);
                }
            }
            Expr::StringLit { .. } => {
                let nc = &e.name_cache;
                for nm in [nc.string, nc.string_of_list, nc.char, nc.char_of_nat, nc.list, nc.list_nil, nc.list_cons,
                           nc.nat].into_iter().flatten() {
                    out.push(nm.idx() as u32);
                }
            }
            Expr::Local { binder_type, .. } => stack.push(binder_type.idx()),
        }
    }
}

fn name_string(e: &ExportFile<'_>, p: NamePtr<'_>) -> String {
    match e.dag.names.get_index(p.idx()).copied().unwrap() {
        Name::Anon => String::new(),
        Name::Str(pfx, s, _) => {
            let head = name_string(e, pfx);
            let part = e.dag.strings.get_index(s.idx()).unwrap().to_string();
            if head.is_empty() { part } else { format!("{}.{}", head, part) }
        }
        Name::Num(pfx, n, _) => {
            let head = name_string(e, pfx);
            if head.is_empty() { n.to_string() } else { format!("{}.{}", head, n) }
        }
    }
}

/// One part of a name, with its kind: `Nat.xor` is [S "Nat", S "xor"], while `«Nat.xor»` is [S "Nat.xor"] and
/// `a.1` with a numeric part is [S "a", N 1]. The printed forms of these can be equal; the structures cannot.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Part {
    S(String),
    N(u64),
}

fn name_parts(e: &ExportFile<'_>, p: NamePtr<'_>) -> Vec<Part> {
    match e.dag.names.get_index(p.idx()).copied().unwrap() {
        Name::Anon => Vec::new(),
        Name::Str(pfx, s, _) => {
            let mut v = name_parts(e, pfx);
            v.push(Part::S(e.dag.strings.get_index(s.idx()).unwrap().to_string()));
            v
        }
        Name::Num(pfx, n, _) => {
            let mut v = name_parts(e, pfx);
            v.push(Part::N(n as u64));
            v
        }
    }
}

impl<'a, 'p> Build<'a, 'p> {
    /// Every pointer of the export's DAG points at a smaller index, because the parser inserts an item only after
    /// its parts. `digest_all` tests that on each read and panics if it ever fails, so a key is never computed
    /// from a digest that is not there yet.
    fn digest_all(&mut self) {
        for i in 0..self.e.dag.names.len() {
            let d = match self.e.dag.names.get_index(i).copied().unwrap() {
                Name::Anon => Hasher::new(b"anon").out(),
                Name::Str(pfx, s, _) => {
                    assert!(pfx.idx() < i, "name {} reads name {}", i, pfx.idx());
                    let mut h = Hasher::new(b"name.str");
                    h.dig(&self.nd[pfx.idx()]);
                    h.bytes(self.e.dag.strings.get_index(s.idx()).unwrap().as_bytes());
                    h.out()
                }
                Name::Num(pfx, n, _) => {
                    assert!(pfx.idx() < i, "name {} reads name {}", i, pfx.idx());
                    let mut h = Hasher::new(b"name.num");
                    h.dig(&self.nd[pfx.idx()]);
                    h.num(n);
                    h.out()
                }
            };
            self.nd.push(d);
        }
        for i in 0..self.e.dag.levels.len() {
            let d = match self.e.dag.levels.get_index(i).copied().unwrap() {
                Level::Zero => Hasher::new(b"level.zero").out(),
                Level::Succ(p, _) => {
                    assert!(p.idx() < i);
                    let mut h = Hasher::new(b"level.succ");
                    h.dig(&self.ld[p.idx()]);
                    h.out()
                }
                Level::Max(l, r, _) => {
                    assert!(l.idx() < i && r.idx() < i);
                    let mut h = Hasher::new(b"level.max");
                    h.dig(&self.ld[l.idx()]).dig(&self.ld[r.idx()]);
                    h.out()
                }
                Level::IMax(l, r, _) => {
                    assert!(l.idx() < i && r.idx() < i);
                    let mut h = Hasher::new(b"level.imax");
                    h.dig(&self.ld[l.idx()]).dig(&self.ld[r.idx()]);
                    h.out()
                }
                Level::Param(n, _) => {
                    let mut h = Hasher::new(b"level.param");
                    h.dig(&self.nd[n.idx()]);
                    h.out()
                }
            };
            self.ld.push(d);
        }
        for i in 0..self.e.dag.exprs.len() {
            let d = match self.e.dag.exprs.get_index(i).copied().unwrap() {
                Expr::Var { dbj_idx, .. } => {
                    let mut h = Hasher::new(b"e.var");
                    h.num(dbj_idx as u64);
                    h.out()
                }
                Expr::Sort { level, .. } => {
                    let mut h = Hasher::new(b"e.sort");
                    h.dig(&self.ld[level.idx()]);
                    h.out()
                }
                Expr::Const { name, levels, .. } => {
                    let mut h = Hasher::new(b"e.const");
                    h.dig(&self.nd[name.idx()]);
                    let ls = self.e.dag.uparams.get_index(levels.idx()).cloned().unwrap();
                    h.num(ls.len() as u64);
                    for l in ls.iter() {
                        h.dig(&self.ld[l.idx()]);
                    }
                    h.out()
                }
                Expr::App { fun, arg, .. } => {
                    assert!(fun.idx() < i && arg.idx() < i);
                    let mut h = Hasher::new(b"e.app");
                    h.dig(&self.ed[fun.idx()]).dig(&self.ed[arg.idx()]);
                    h.out()
                }
                // No binder name and no binder style (the parser drops both, parser.rs ExprLambda): the body refers
                // to its binders by de Bruijn index (e.var). The same messages as the Lean checker's keys.
                Expr::Pi { binder_type, body, .. } | Expr::Lambda { binder_type, body, .. } => {
                    assert!(binder_type.idx() < i && body.idx() < i);
                    let tag: &[u8] = match self.e.dag.exprs.get_index(i).copied().unwrap() {
                        Expr::Pi { .. } => b"e.pi",
                        _ => b"e.lambda",
                    };
                    let mut h = Hasher::new(tag);
                    h.dig(&self.ed[binder_type.idx()]).dig(&self.ed[body.idx()]);
                    h.out()
                }
                Expr::Let { binder_type, val, body, nondep, .. } => {
                    assert!(binder_type.idx() < i && val.idx() < i && body.idx() < i);
                    let mut h = Hasher::new(b"e.let");
                    h.dig(&self.ed[binder_type.idx()]).dig(&self.ed[val.idx()]).dig(&self.ed[body.idx()]);
                    h.num(nondep as u64);
                    h.out()
                }
                Expr::Proj { ty_name, idx, structure, .. } => {
                    assert!(structure.idx() < i);
                    let mut h = Hasher::new(b"e.proj");
                    h.dig(&self.nd[ty_name.idx()]).num(idx as u64).dig(&self.ed[structure.idx()]);
                    h.out()
                }
                Expr::NatLit { ptr, .. } => {
                    let mut h = Hasher::new(b"e.natLit");
                    let n = self.e.dag.bignums.as_ref().expect("nat literal without the bignum table")
                        .get_index(ptr.idx()).unwrap().to_str_radix(10);
                    h.bytes(n.as_bytes());
                    h.out()
                }
                Expr::StringLit { ptr, .. } => {
                    let mut h = Hasher::new(b"e.stringLit");
                    h.bytes(self.e.dag.strings.get_index(ptr.idx()).unwrap().as_bytes());
                    h.out()
                }
                Expr::Local { binder_type, id, .. } => {
                    // The export writes no free variable; a checker makes them. Hashed for completeness.
                    let mut h = Hasher::new(b"e.local");
                    h.dig(&self.ed[binder_type.idx()]);
                    h.num(match id {
                        FVarId::DbjLevel(l) => l as u64,
                        FVarId::Unique(u) => u as u64 | (1 << 32),
                    });
                    h.out()
                }
            };
            self.ed.push(d);
        }
    }
}

fn hint_code(h: ReducibilityHint) -> u64 {
    match h {
        ReducibilityHint::Opaque => 0,
        ReducibilityHint::Abbrev => 1,
        ReducibilityHint::Regular(n) => 2 + n as u64,
    }
}

/// Controls only, built only with the cargo feature `controls`: DECLVERDICTS_WEAKEN=def_value leaves a definition's
/// value out of its signature closure, DECLVERDICTS_WEAKEN=unfold makes a record apply without its unfold list, and
/// the other values below each make the key or the record miss something a check reads, so that a test can show
/// that shadow mode reports a disagreement. The report line names the weakening. A build without the feature, the
/// one a grade runs, never reads the variable.
#[cfg(feature = "controls")]
pub fn weakened() -> Option<String> {
    std::env::var("DECLVERDICTS_WEAKEN").ok().filter(|v| !v.is_empty())
}

/// Without the cargo feature `controls`: no weakening, whatever the environment holds.
#[cfg(not(feature = "controls"))]
pub fn weakened() -> Option<String> {
    None
}

/// DECLVERDICTS_MEMSTAT=1 (measurement only): resident memory at each phase, from /proc/self/status.
pub fn memstat(tag: &str) {
    if std::env::var("DECLVERDICTS_MEMSTAT").map(|v| !v.is_empty()).unwrap_or(false) {
        let s = std::fs::read_to_string("/proc/self/status").unwrap_or_default();
        let f = |k: &str| s.lines().find(|l| l.starts_with(k)).map(|l| l[k.len()..].trim().to_string()).unwrap_or_default();
        static T0: OnceLock<std::time::Instant> = OnceLock::new();
        let t = T0.get_or_init(std::time::Instant::now).elapsed().as_secs_f64();
        eprintln!("declverdicts: mem {} at {:.1} s VmRSS {} VmHWM {}", tag, t, f("VmRSS:"), f("VmHWM:"));
    }
}

/// The keys of every declaration of `e`.
pub fn keys_of(e: &ExportFile<'_>) -> Keys {
    let drop_def_value = weakened().as_deref() == Some("def_value");
    // DECLVERDICTS_WEAKEN=types: the signature digest leaves out the declaration's type, so a user's key B misses a
    // changed type of what it uses (a control of the read trace only)
    let drop_types = weakened().as_deref() == Some("types");
    let t0 = std::time::Instant::now();
    memstat("keys.start");
    let mut b = Build { e, nd: Vec::new(), ld: Vec::new(), ed: Vec::new() };
    b.digest_all();
    if std::env::var("DECLVERDICTS_MEMSTAT").map(|v| !v.is_empty()).unwrap_or(false) {
        eprintln!("declverdicts: mem nodes names {} levels {} exprs {}; digests {} MiB",
                  b.nd.len(), b.ld.len(), b.ed.len(), (b.nd.len() + b.ld.len() + b.ed.len()) * 32 >> 20);
    }
    memstat("keys.digest_all");
    let mut stamp: Vec<u32> = vec![0; e.dag.exprs.len()];
    let mut gen: u32 = 0;
    let mut stack: Vec<usize> = Vec::new();
    let n = e.declars.len();
    // name index -> declaration position
    let mut name_to_decl: FxHashMap<u32, usize> = new_fx_hash_map();
    for (i, (name, d)) in e.declars.iter().enumerate() {
        name_to_decl.insert(name.idx() as u32, i);
        // an inductive's constructors and recursors are declarations of their own, so nothing else to bind
        let _ = d;
    }
    let mut content: Vec<Dig> = Vec::with_capacity(n);
    let mut sig_content: Vec<Dig> = Vec::with_capacity(n);
    let mut deps: Vec<Vec<usize>> = Vec::with_capacity(n);
    let mut sig_deps: Vec<Vec<usize>> = Vec::with_capacity(n);
    let mut names: Vec<String> = Vec::with_capacity(n);
    // the parts each digest hashes (PART_*), set beside each hash call below; the read trace checks reads against them
    let mut content_parts: Vec<u8> = Vec::with_capacity(n);
    let mut sig_parts: Vec<u8> = Vec::with_capacity(n);
    for (_, d) in e.declars.iter() {
        let info = d.info();
        let uparams = e.dag.uparams.get_index(info.uparams.idx()).cloned().unwrap();
        // sig_refs: what the signature part names; val_refs: what only the rest names (a theorem's or an opaque's
        // value, a definition's value under the def_value fault); refs = both
        gen += 1;
        let mut sig_refs: Vec<u32> = Vec::new();
        let mut val_refs: Vec<u32> = Vec::new();
        walk_refs(e, info.ty.idx(), &mut stamp, gen, &mut stack, &mut sig_refs);
        let mut h = Hasher::new(decl_tag(d));
        h.dig(&b.nd[info.name.idx()]).num(uparams.len() as u64);
        for l in uparams.iter() {
            h.dig(&b.ld[l.idx()]);
        }
        h.dig(&b.ed[info.ty.idx()]);
        let mut cp: u8 = PART_HEAD;
        let mut sp: u8 = 0;
        // the signature part: everything but a theorem's or an opaque's value
        let mut sh = Hasher::new(decl_tag(d));
        sh.dig(&b.nd[info.name.idx()]).num(uparams.len() as u64);
        for l in uparams.iter() {
            sh.dig(&b.ld[l.idx()]);
        }
        if !drop_types {
            sh.dig(&b.ed[info.ty.idx()]);
            sp |= PART_HEAD;
        }
        match d {
            Declar::Theorem { val, .. } | Declar::Opaque { val, .. } => {
                h.dig(&b.ed[val.idx()]);
                cp |= PART_VALUE;
                walk_refs(e, val.idx(), &mut stamp, gen, &mut stack, &mut val_refs);
            }
            Declar::Definition { val, hint, .. } => {
                h.dig(&b.ed[val.idx()]).num(hint_code(*hint));
                cp |= PART_VALUE | PART_HINT;
                if !drop_def_value {
                    sh.dig(&b.ed[val.idx()]).num(hint_code(*hint));
                    sp |= PART_VALUE | PART_HINT;
                    walk_refs(e, val.idx(), &mut stamp, gen, &mut stack, &mut sig_refs);
                } else {
                    walk_refs(e, val.idx(), &mut stamp, gen, &mut stack, &mut val_refs);
                }
            }
            Declar::Axiom { .. } | Declar::Quot { .. } => {}
            Declar::Inductive(i) => {
                for (tag, arr) in [(b"ind.all\0", &i.all_ind_names), (b"ind.ctor", &i.all_ctor_names)] {
                    h.bytes(tag).num(arr.len() as u64);
                    sh.bytes(tag).num(arr.len() as u64);
                    for nm in arr.iter() {
                        h.dig(&b.nd[nm.idx()]);
                        sh.dig(&b.nd[nm.idx()]);
                    }
                }
                h.num(i.is_recursive as u64).num(i.is_nested as u64).num(i.num_params as u64).num(i.num_indices as u64);
                sh.num(i.is_recursive as u64).num(i.is_nested as u64).num(i.num_params as u64)
                    .num(i.num_indices as u64);
                cp |= PART_RULE;
                sp |= PART_RULE;
            }
            Declar::Constructor(c) => {
                h.dig(&b.nd[c.inductive_name.idx()]).num(c.ctor_idx as u64).num(c.num_params as u64)
                    .num(c.num_fields as u64);
                sh.dig(&b.nd[c.inductive_name.idx()]).num(c.ctor_idx as u64).num(c.num_params as u64)
                    .num(c.num_fields as u64);
                sig_refs.push(c.inductive_name.idx() as u32);
                cp |= PART_RULE;
                sp |= PART_RULE;
            }
            Declar::Recursor(r) => {
                h.num(r.all_inductives.len() as u64);
                sh.num(r.all_inductives.len() as u64);
                for nm in r.all_inductives.iter() {
                    h.dig(&b.nd[nm.idx()]);
                    sh.dig(&b.nd[nm.idx()]);
                    sig_refs.push(nm.idx() as u32);
                }
                h.num(r.num_params as u64).num(r.num_indices as u64).num(r.num_motives as u64)
                    .num(r.num_minors as u64).num(r.is_k as u64).num(r.rec_rules.len() as u64);
                sh.num(r.num_params as u64).num(r.num_indices as u64).num(r.num_motives as u64)
                    .num(r.num_minors as u64).num(r.is_k as u64).num(r.rec_rules.len() as u64);
                for rule in r.rec_rules.iter() {
                    h.dig(&b.nd[rule.ctor_name.idx()]).num(rule.ctor_telescope_size_wo_params as u64)
                        .dig(&b.ed[rule.val.idx()]);
                    sh.dig(&b.nd[rule.ctor_name.idx()]).num(rule.ctor_telescope_size_wo_params as u64)
                        .dig(&b.ed[rule.val.idx()]);
                    sig_refs.push(rule.ctor_name.idx() as u32);
                    walk_refs(e, rule.val.idx(), &mut stamp, gen, &mut stack, &mut sig_refs);
                }
                cp |= PART_RULE;
                sp |= PART_RULE;
            }
        }
        let mut refs = sig_refs.clone();
        refs.extend_from_slice(&val_refs);
        content.push(h.out());
        sig_content.push(sh.out());
        content_parts.push(cp);
        sig_parts.push(sp);
        names.push(name_string(e, info.name));
        let me = names.len() - 1;
        let resolve = |v: Vec<u32>, me: usize| -> Vec<usize> {
            let mut out: Vec<usize> = v
                .into_iter()
                .filter_map(|x| name_to_decl.get(&x).copied())
                .filter(|j| *j != me)
                .collect();
            out.sort_unstable();
            out.dedup();
            out
        };
        deps.push(resolve(refs, me));
        sig_deps.push(resolve(sig_refs, me));
    }
    // the per-expression digests and the walk's tables are not needed past this point: free them before the checks
    drop(b);
    drop(stamp);
    drop(stack);
    memstat("keys.decls");
    // An inductive block (its types, constructors and recursors) is one unit. A check
    // can read a member that its terms do not name: a projection `proj S i e` names only `S` and reads the type of
    // `S`'s constructor; unit-like and structure eta read the constructor and its field count. So each member's
    // content holds the whole block's, and each member depends on what any member of the block names outside it.
    fn find(p: &mut [usize], x: usize) -> usize {
        let mut r = x;
        while p[r] != r {
            r = p[r];
        }
        let mut y = x;
        while p[y] != r {
            let nx = p[y];
            p[y] = r;
            y = nx;
        }
        r
    }
    fn join(p: &mut [usize], a: usize, b: usize) {
        let (ra, rb) = (find(p, a), find(p, b));
        if ra != rb {
            // the root is the block's first position in the export
            let (lo, hi) = if ra < rb { (ra, rb) } else { (rb, ra) };
            p[hi] = lo;
        }
    }
    let mut parent: Vec<usize> = (0..n).collect();
    for (i, (_, d)) in e.declars.iter().enumerate() {
        let mut block_names: Vec<u32> = Vec::new();
        match d {
            Declar::Inductive(ind) => {
                block_names.extend(ind.all_ind_names.iter().map(|nm| nm.idx() as u32));
                block_names.extend(ind.all_ctor_names.iter().map(|nm| nm.idx() as u32));
            }
            Declar::Constructor(c) => block_names.push(c.inductive_name.idx() as u32),
            Declar::Recursor(r) => block_names.extend(r.all_inductives.iter().map(|nm| nm.idx() as u32)),
            _ => {}
        }
        for x in block_names {
            if let Some(&j) = name_to_decl.get(&x) {
                join(&mut parent, i, j);
            }
        }
    }
    let root: Vec<usize> = (0..n).map(|i| find(&mut parent, i)).collect();
    let mut members: HashMap<usize, Vec<usize>> = HashMap::new();
    for i in 0..n {
        members.entry(root[i]).or_default().push(i);
    }
    let mut blocks = 0usize;
    // DECLVERDICTS_WEAKEN=block: each member keeps only its own content (a control only)
    let drop_blocks = weakened().as_deref() == Some("block");
    for (r, ms) in members.iter() {
        if ms.len() < 2 || drop_blocks {
            continue;
        }
        blocks += 1;
        let digest_of = |tag: &[u8], parts: &Vec<Dig>| -> Dig {
            let mut v = parts.clone();
            v.sort_unstable();
            let mut h = Hasher::new(tag);
            h.num(v.len() as u64);
            for d in &v {
                h.dig(d);
            }
            h.out()
        };
        let block = digest_of(b"block", &ms.iter().map(|&m| content[m]).collect());
        let block_sig = digest_of(b"block-sig", &ms.iter().map(|&m| sig_content[m]).collect());
        let outside = |v: &Vec<Vec<usize>>| -> Vec<usize> {
            let mut o: Vec<usize> = ms.iter().flat_map(|&m| v[m].iter().copied()).filter(|&j| root[j] != *r).collect();
            o.sort_unstable();
            o.dedup();
            o
        };
        let (bdeps, bsig_deps) = (outside(&deps), outside(&sig_deps));
        for &m in ms {
            let mut h = Hasher::new(b"member");
            h.dig(&block).dig(&content[m]);
            content[m] = h.out();
            let mut h = Hasher::new(b"member-sig");
            h.dig(&block_sig).dig(&sig_content[m]);
            sig_content[m] = h.out();
            deps[m] = bdeps.clone();
            sig_deps[m] = bsig_deps.clone();
        }
    }
    // Closures, in the export's order. nanoda checks a declaration against the declarations before it only
    // (env.rs get_old_declar, `cutoff`), so a dependency at or after the position of the declaration's unit
    // changes what the check sees although no content changes. Such a declaration, and everything that depends on
    // it, gets keys from this run's nonce: no stored record matches them, and they are checked again.
    let nonce: Dig = {
        let t = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map(|d| d.as_nanos()).unwrap_or(0);
        let mut h = Hasher::new(b"nonce");
        h.num(t as u64).num((t >> 64) as u64).num(std::process::id() as u64);
        h.out()
    };
    let poison = |tag: &[u8], i: usize| -> Dig {
        let mut h = Hasher::new(tag);
        h.dig(&nonce).num(i as u64);
        h.out()
    };
    let mut full: Vec<Dig> = vec![[0u8; 32]; n];
    let mut sigc: Vec<Dig> = vec![[0u8; 32]; n];
    let mut poisoned = vec![false; n];
    // DECLVERDICTS_WEAKEN=block reproduces the key before blocks (a control only): a later dependency counts by its
    // name alone, as that key did, instead of poisoning.
    let by_name_only = |j: usize| -> Dig {
        let mut h = Hasher::new(b"forward");
        h.bytes(names[j].as_bytes());
        h.out()
    };
    for i in 0..n {
        let first = root[i];
        if drop_blocks {
            let pick = |v: &Vec<usize>, c: &Vec<Dig>| -> Vec<Dig> {
                let mut ds: Vec<Dig> = v.iter().map(|&j| if j < i { c[j] } else { by_name_only(j) }).collect();
                ds.sort_unstable();
                ds
            };
            let (ds, ss) = (pick(&deps[i], &full), pick(&sig_deps[i], &sigc));
            let mut h = Hasher::new(b"full");
            h.dig(&content[i]).num(ds.len() as u64);
            for d in &ds {
                h.dig(d);
            }
            full[i] = h.out();
            let mut h = Hasher::new(b"sigclosure");
            h.dig(&sig_content[i]).num(ss.len() as u64);
            for d in &ss {
                h.dig(d);
            }
            sigc[i] = h.out();
            continue;
        }
        let late = deps[i].iter().chain(sig_deps[i].iter()).any(|&j| j >= first);
        if late || deps[i].iter().chain(sig_deps[i].iter()).any(|&j| poisoned[j]) {
            poisoned[i] = true;
            full[i] = poison(b"poison-full", i);
            sigc[i] = poison(b"poison-sig", i);
            continue;
        }
        let mut ds: Vec<Dig> = deps[i].iter().map(|&j| full[j]).collect();
        ds.sort_unstable();
        let mut h = Hasher::new(b"full");
        h.dig(&content[i]).num(ds.len() as u64);
        for d in &ds {
            h.dig(d);
        }
        full[i] = h.out();
        let mut ds: Vec<Dig> = sig_deps[i].iter().map(|&j| sigc[j]).collect();
        ds.sort_unstable();
        let mut h = Hasher::new(b"sigclosure");
        h.dig(&sig_content[i]).num(ds.len() as u64);
        for d in &ds {
            h.dig(d);
        }
        sigc[i] = h.out();
    }
    let n_poisoned = poisoned.iter().filter(|x| **x).count();
    let mut by_name: HashMap<String, usize> = HashMap::with_capacity(n);
    for (i, nm) in names.iter().enumerate() {
        by_name.insert(nm.clone(), i);
    }
    // The primitives are found by the structure of their names, never by the printed form: a declaration named
    // `«Nat.xor»` prints as `Nat.xor` too. DECLVERDICTS_WEAKEN=printed_prims looks them up by the
    // printed form, as before (a control only).
    let by_printed = weakened().as_deref() == Some("printed_prims");
    let mut by_parts: HashMap<Vec<Part>, usize> = HashMap::with_capacity(n);
    for (i, (name, _)) in e.declars.iter().enumerate() {
        by_parts.insert(name_parts(e, *name), i);
    }
    let prim_index = |prim: &str| -> Option<usize> {
        if by_printed {
            by_name.get(prim).copied()
        } else {
            by_parts.get(&prim.split('.').map(|x| Part::S(x.to_string())).collect::<Vec<Part>>()).copied()
        }
    };
    let mut fh = Hasher::new(b"kernel-env");
    let mut prims_absent: Vec<&'static str> = Vec::new();
    let mut prims_found: Vec<u32> = Vec::new();
    for prim in PRIMS {
        fh.bytes(prim.as_bytes());
        match prim_index(prim) {
            Some(i) => {
                fh.num(1);
                fh.dig(&full[i]);
                prims_found.push(i as u32);
            }
            None => {
                fh.num(0);
                prims_absent.push(prim);
            }
        }
    }
    let env_fp = fh.out();
    let mut key_a = Vec::with_capacity(n);
    let mut key_b = Vec::with_capacity(n);
    for i in 0..n {
        if poisoned[i] {
            key_a.push(poison(b"poison-keyA", i));
            key_b.push(poison(b"poison-keyB", i));
            continue;
        }
        let mut h = Hasher::new(b"keyA");
        h.dig(&env_fp).dig(&full[i]);
        key_a.push(h.out());
        let mut ds: Vec<Dig> =
            deps[i].iter().map(|&j| if drop_blocks && j >= i { by_name_only(j) } else { sigc[j] }).collect();
        ds.sort_unstable();
        let mut h = Hasher::new(b"keyB");
        h.dig(&env_fp).dig(&content[i]).num(ds.len() as u64);
        for d in &ds {
            h.dig(d);
        }
        key_b.push(h.out());
    }
    memstat("keys.end");
    let graph = if trace_on() {
        let to32 = |v: &Vec<Vec<usize>>| -> Vec<Vec<u32>> {
            v.iter().map(|x| x.iter().map(|&j| j as u32).collect()).collect()
        };
        let kinds: Vec<(bool, bool)> = e.declars.values()
            .map(|d| (skippable(d), matches!(d, Declar::Theorem { .. }))).collect();
        Some(Graph {
            content_parts,
            sig_parts,
            deps: to32(&deps),
            sig_deps: to32(&sig_deps),
            // under the block fault each member is a unit of its own, as its key then is
            unit: (0..n).map(|i| if drop_blocks { i as u32 } else { root[i] as u32 }).collect(),
            prims: prims_found,
            poisoned: poisoned.clone(),
            skippable: kinds.iter().map(|k| k.0).collect(),
            theorem: kinds.iter().map(|k| k.1).collect(),
        })
    } else {
        None
    };
    Keys { key_a, key_b, names, by_name, env_fp, prims_absent, blocks, poisoned: n_poisoned,
           seconds: t0.elapsed().as_secs_f64(), graph }
}

fn decl_tag(d: &Declar<'_>) -> &'static [u8] {
    match d {
        Declar::Axiom { .. } => b"d.axiom",
        Declar::Quot { .. } => b"d.quot",
        Declar::Theorem { .. } => b"d.thm",
        Declar::Definition { .. } => b"d.def",
        Declar::Opaque { .. } => b"d.opaque",
        Declar::Inductive(..) => b"d.inductive",
        Declar::Constructor(..) => b"d.ctor",
        Declar::Recursor(..) => b"d.rec",
    }
}

// ------------------------------------------------------------------ what each check unfolded

use std::cell::Cell;
use std::sync::OnceLock;

thread_local! {
    /// the declaration that this thread checks now, as a position in `ExportFile::declars`
    static CURRENT: Cell<usize> = const { Cell::new(usize::MAX) };
}

static RECORD: OnceLock<Unfolds> = OnceLock::new();

/// Switch the recording on. Call it before any check; `check_declar` and `unfold_def` do nothing without it.
pub fn start_recording() {
    let _ = RECORD.set(Unfolds::new());
}

pub fn recording() -> Option<&'static Unfolds> {
    RECORD.get()
}

/// `ExportFile::check_declar` calls this with the position of the declaration it is about to check.
pub fn set_current(i: usize) {
    if RECORD.get().is_some() {
        CURRENT.with(|c| c.set(i));
        if trace_on() {
            READS.with(|r| r.borrow_mut().clear());
            UNF.with(|u| u.borrow_mut().clear());
        }
    }
}

/// A control only, built only with the cargo feature `controls` (DECLVERDICTS_WEAKEN=lastpass): forget what the
/// current declaration's check has unfolded so far, as a record of the deciding pass alone would.
/// `ExportFile::check_declar` calls it when a pass is abandoned.
#[cfg(feature = "controls")]
pub fn forget_current_if_weakened() {
    if weakened().as_deref() == Some("lastpass") {
        if let Some(u) = RECORD.get() {
            let c = CURRENT.with(|c| c.get());
            u.rows.lock().unwrap().retain(|(x, _)| *x != c);
            UNF.with(|u| u.borrow_mut().clear());
        }
    }
}

/// `TypeChecker::unfold_def` calls this when it unfolds the proof of a theorem.
pub fn note_theorem_unfold(theorem: usize) {
    if let Some(u) = RECORD.get() {
        let c = CURRENT.with(|c| c.get());
        if c != usize::MAX {
            // A control only, built only with the cargo feature `controls` (DECLVERDICTS_WEAKEN=shared_cache): a
            // theorem that an earlier check (of another declaration) already unfolded is not recorded again, as if
            // a cache shared between declarations answered the later check.
            #[cfg(feature = "controls")]
            if weakened().as_deref() == Some("shared_cache")
                && u.rows.lock().unwrap().iter().any(|(x, t)| *t == theorem && *x != c)
            {
                return;
            }
            u.note(c, theorem);
            if trace_on() {
                UNF.with(|u| u.borrow_mut().push(theorem as u32));
            }
        }
    }
}

// ------------------------------------------------------------------ the read trace
//
// DECLVERDICTS_TRACE=1 (measurement only): every read of the environment by a check is noted with the part it read
// (Env, env.rs: get_old_declar, the inductive accessors, get_declar_val; TypeChecker::get_applied_def for a hint).
// After each check of a skippable declaration d, each read is tested against what d's keys hash: key A covers the
// content of d's unit and of everything reachable from it by dependencies; key B covers d's content and the
// signature part of everything reachable from d's dependencies by signature dependencies, plus the content closure of
// each theorem whose proof d's check unfolded (its record holds that theorem's key A); both cover the content
// closure of the kernel's primitives (the environment fingerprint). The parts each digest hashes are flags set beside
// the hash calls in `keys_of`, so a key that leaves a part out (a fault) shows up as an uncovered read.

/// kind, universe parameters and type (Env::get_declar)
pub const PART_HEAD: u8 = 1;
/// a definition's or a theorem's value (Env::get_declar_val)
pub const PART_VALUE: u8 = 2;
/// a definition's reducibility hint (TypeChecker::get_applied_def)
pub const PART_HINT: u8 = 4;
/// an inductive type's, constructor's or recursor's data (Env::get_inductive, get_constructor, get_recursor)
pub const PART_RULE: u8 = 8;

fn part_name(p: u8) -> &'static str {
    match p {
        PART_HEAD => "type",
        PART_VALUE => "value",
        PART_HINT => "hint",
        PART_RULE => "rules",
        _ => "?",
    }
}

static TRACE_ON: std::sync::LazyLock<bool> =
    std::sync::LazyLock::new(|| std::env::var("DECLVERDICTS_TRACE").map(|v| !v.is_empty()).unwrap_or(false));

pub fn trace_on() -> bool {
    *TRACE_ON
}

thread_local! {
    /// the current check's reads: entry position -> parts read
    static READS: std::cell::RefCell<FxHashMap<u32, u8>> = std::cell::RefCell::new(new_fx_hash_map());
    /// the theorems whose proof the current check unfolded (as the record has them)
    static UNF: std::cell::RefCell<Vec<u32>> = const { std::cell::RefCell::new(Vec::new()) };
    /// the search's marks, one per declaration, and the current mark
    static MARKS: std::cell::RefCell<(Vec<u32>, u32)> = const { std::cell::RefCell::new((Vec::new(), 0)) };
}

/// Env::get_old_declar and the accessors: the current check reads `part` of the entry at position `entry`.
#[inline]
pub fn note_read(entry: usize, part: u8) {
    if !trace_on() {
        return;
    }
    if CURRENT.with(|c| c.get()) == usize::MAX {
        return;
    }
    READS.with(|r| *r.borrow_mut().entry(entry as u32).or_insert(0) |= part);
}

/// A read of the temporary extension (nested inductives, inside the check of an inductive block only).
#[inline]
pub fn note_temp_read() {
    if trace_on() {
        if let Some(c) = COVER.get() {
            c.temp.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        }
    }
}

/// The trace's state for the run: the graph taken from the keys, unit adjacency, the primitives' closure, counters.
pub struct Cover {
    g: Graph,
    names: Vec<String>,
    unit_deps: Vec<Vec<u32>>,
    unit_sig: Vec<Vec<u32>>,
    env_unit: Vec<bool>,
    traced: std::sync::atomic::AtomicU64,
    asserted: std::sync::atomic::AtomicU64,
    reads: [std::sync::atomic::AtomicU64; 4],
    own: std::sync::atomic::AtomicU64,
    by_env: std::sync::atomic::AtomicU64,
    temp: std::sync::atomic::AtomicU64,
    unc_a: [std::sync::atomic::AtomicU64; 4],
    unc_b: [std::sync::atomic::AtomicU64; 4],
    decls_a: std::sync::atomic::AtomicU64,
    decls_b: std::sync::atomic::AtomicU64,
    examples: Mutex<Vec<String>>,
}

static COVER: OnceLock<Cover> = OnceLock::new();

fn part_slot(p: u8) -> usize {
    match p {
        PART_HEAD => 0,
        PART_VALUE => 1,
        PART_HINT => 2,
        _ => 3,
    }
}

/// Sets up the trace's state from the keys' graph (called once, before the checks).
pub fn start_trace(g: Graph, names: Vec<String>) {
    use std::sync::atomic::AtomicU64;
    let n = g.unit.len();
    let mut unit_deps: Vec<Vec<u32>> = vec![Vec::new(); n];
    let mut unit_sig: Vec<Vec<u32>> = vec![Vec::new(); n];
    for i in 0..n {
        let u = g.unit[i] as usize;
        for &j in &g.deps[i] {
            let v = g.unit[j as usize];
            if v as usize != u {
                unit_deps[u].push(v);
            }
        }
        for &j in &g.sig_deps[i] {
            let v = g.unit[j as usize];
            if v as usize != u {
                unit_sig[u].push(v);
            }
        }
    }
    for v in unit_deps.iter_mut().chain(unit_sig.iter_mut()) {
        v.sort_unstable();
        v.dedup();
    }
    // the primitives' content closure: what the environment fingerprint hashes (full[] of each primitive)
    let mut env_unit = vec![false; n];
    let mut stack: Vec<u32> = g.prims.iter().map(|&p| g.unit[p as usize]).collect();
    while let Some(u) = stack.pop() {
        if env_unit[u as usize] {
            continue;
        }
        env_unit[u as usize] = true;
        stack.extend(unit_deps[u as usize].iter().copied());
    }
    let z = || AtomicU64::new(0);
    let _ = COVER.set(Cover {
        g, names, unit_deps, unit_sig, env_unit,
        traced: z(), asserted: z(), reads: [z(), z(), z(), z()], own: z(), by_env: z(), temp: z(),
        unc_a: [z(), z(), z(), z()], unc_b: [z(), z(), z(), z()], decls_a: z(), decls_b: z(),
        examples: Mutex::new(Vec::new()),
    });
}

/// From the units in `starts` (each counted as reached), along `adj`, until every unit in `want` is reached; what
/// stays in `want` is not reachable.
fn reach(starts: &[u32], adj: &[Vec<u32>], want: &mut FxHashMap<u32, ()>) {
    if want.is_empty() {
        return;
    }
    MARKS.with(|m| {
        let mut m = m.borrow_mut();
        let n = adj.len();
        if m.0.len() != n {
            m.0 = vec![0; n];
            m.1 = 0;
        }
        m.1 = m.1.wrapping_add(1);
        if m.1 == 0 {
            m.0.iter_mut().for_each(|x| *x = 0);
            m.1 = 1;
        }
        let gen = m.1;
        let mut stack: Vec<u32> = Vec::new();
        for &s in starts {
            if m.0[s as usize] != gen {
                m.0[s as usize] = gen;
                stack.push(s);
            }
        }
        while let Some(u) = stack.pop() {
            want.remove(&u);
            if want.is_empty() {
                return;
            }
            for &v in &adj[u as usize] {
                if m.0[v as usize] != gen {
                    m.0[v as usize] = gen;
                    stack.push(v);
                }
            }
        }
    });
}

/// `ExportFile::check_at` calls this after each check: the current check's reads against its keys.
pub fn trace_flush(d: usize) {
    use std::sync::atomic::Ordering::Relaxed;
    if !trace_on() {
        return;
    }
    let c = match COVER.get() {
        Some(c) => c,
        None => return,
    };
    let reads: Vec<(u32, u8)> = READS.with(|r| r.borrow_mut().drain().collect());
    let unf: Vec<u32> = UNF.with(|u| std::mem::take(&mut *u.borrow_mut()));
    c.traced.fetch_add(1, Relaxed);
    for &(_, p) in &reads {
        for bit in [PART_HEAD, PART_VALUE, PART_HINT, PART_RULE] {
            if p & bit != 0 {
                c.reads[part_slot(bit)].fetch_add(1, Relaxed);
            }
        }
    }
    let g = &c.g;
    if !g.skippable[d] || g.poisoned[d] {
        return;
    }
    c.asserted.fetch_add(1, Relaxed);
    let ud = g.unit[d];
    // (entry, one part) that neither d's own unit nor the primitives' closure covers
    let mut need: Vec<(u32, u8)> = Vec::new();
    for &(n, p) in &reads {
        for bit in [PART_HEAD, PART_VALUE, PART_HINT, PART_RULE] {
            if p & bit == 0 {
                continue;
            }
            let un = g.unit[n as usize];
            let has = g.content_parts[n as usize] & bit != 0;
            if un == ud && has {
                c.own.fetch_add(1, Relaxed);
            } else if c.env_unit[un as usize] && has {
                c.by_env.fetch_add(1, Relaxed);
            } else {
                need.push((n, bit));
            }
        }
    }
    if need.is_empty() {
        return;
    }
    let report = |key: &str, left: &[(u32, u8)], unc: &[std::sync::atomic::AtomicU64; 4],
                      decls: &std::sync::atomic::AtomicU64| {
        if left.is_empty() {
            return;
        }
        decls.fetch_add(1, Relaxed);
        for &(_, bit) in left {
            unc[part_slot(bit)].fetch_add(1, Relaxed);
        }
        let mut ex = c.examples.lock().unwrap();
        for &(n, bit) in left.iter().take(3) {
            if ex.len() < 40 {
                ex.push(format!("declverdicts: UNCOVERED {} {} reads the {} of {}", key, c.names[d], part_name(bit),
                                c.names[n as usize]));
            }
        }
    };
    // key A: the content closure of d's unit
    {
        let mut left: Vec<(u32, u8)> = Vec::new();
        let mut want: FxHashMap<u32, ()> = new_fx_hash_map();
        for &(n, bit) in &need {
            if g.content_parts[n as usize] & bit != 0 {
                want.insert(g.unit[n as usize], ());
            }
        }
        reach(&[ud], &c.unit_deps, &mut want);
        for &(n, bit) in &need {
            let un = g.unit[n as usize];
            if g.content_parts[n as usize] & bit == 0 || want.contains_key(&un) {
                left.push((n, bit));
            }
        }
        report("keyA", &left, &c.unc_a, &c.decls_a);
    }
    // key B: the signature closure of d's dependencies, then the content closure of each unfolded theorem
    {
        let mut want: FxHashMap<u32, ()> = new_fx_hash_map();
        for &(n, bit) in &need {
            if g.sig_parts[n as usize] & bit != 0 {
                want.insert(g.unit[n as usize], ());
            }
        }
        let mut starts: Vec<u32> = g.deps[d].iter().map(|&j| g.unit[j as usize]).collect();
        starts.sort_unstable();
        starts.dedup();
        reach(&starts, &c.unit_sig, &mut want);
        let mut rest: Vec<(u32, u8)> = Vec::new();
        for &(n, bit) in &need {
            let un = g.unit[n as usize];
            if g.sig_parts[n as usize] & bit == 0 || want.contains_key(&un) {
                rest.push((n, bit));
            }
        }
        let mut left: Vec<(u32, u8)> = Vec::new();
        if !rest.is_empty() {
            let mut want: FxHashMap<u32, ()> = new_fx_hash_map();
            for &(n, bit) in &rest {
                if g.content_parts[n as usize] & bit != 0 {
                    want.insert(g.unit[n as usize], ());
                }
            }
            let mut starts: Vec<u32> = unf.iter().map(|&t| g.unit[t as usize]).collect();
            starts.sort_unstable();
            starts.dedup();
            if starts.is_empty() {
                left = rest;
            } else {
                reach(&starts, &c.unit_deps, &mut want);
                for &(n, bit) in &rest {
                    let un = g.unit[n as usize];
                    if g.content_parts[n as usize] & bit == 0 || want.contains_key(&un) {
                        left.push((n, bit));
                    }
                }
            }
        }
        report("keyB", &left, &c.unc_b, &c.decls_b);
    }
}

/// The trace's report line and its examples, after the checks; None without the trace.
pub fn trace_report() -> Option<String> {
    use std::sync::atomic::Ordering::Relaxed;
    if !trace_on() {
        return None;
    }
    let c = match COVER.get() {
        Some(c) => c,
        None => return Some("declverdicts: trace: UNKNOWN: the trace had no graph (keys without DECLVERDICTS_TRACE?)".into()),
    };
    let r: Vec<u64> = c.reads.iter().map(|x| x.load(Relaxed)).collect();
    let ua: Vec<u64> = c.unc_a.iter().map(|x| x.load(Relaxed)).collect();
    let ub: Vec<u64> = c.unc_b.iter().map(|x| x.load(Relaxed)).collect();
    let total: u64 = r.iter().sum();
    let mut s = String::new();
    for l in c.examples.lock().unwrap().iter() {
        s.push_str(l);
        s.push('\n');
    }
    if total == 0 {
        s.push_str("declverdicts: trace: UNKNOWN: no read was recorded");
        return Some(s);
    }
    s.push_str(&format!(
        "declverdicts: trace{}: checks traced {}, asserted {} (skippable, not poisoned); reads {} (type {}, value {}, \
         hint {}, rules {}); own unit {}, primitives' closure {}, nested-extension reads {}; \
         key A uncovered {} in {} declarations (type {}, value {}, hint {}, rules {}); \
         key B uncovered {} in {} declarations (type {}, value {}, hint {}, rules {})",
        weakened().map(|w| format!(" (KEY WEAKENED ON PURPOSE: {})", w)).unwrap_or_default(),
        c.traced.load(Relaxed), c.asserted.load(Relaxed), total, r[0], r[1], r[2], r[3],
        c.own.load(Relaxed), c.by_env.load(Relaxed), c.temp.load(Relaxed),
        ua.iter().sum::<u64>(), c.decls_a.load(Relaxed), ua[0], ua[1], ua[2], ua[3],
        ub.iter().sum::<u64>(), c.decls_b.load(Relaxed), ub[0], ub[1], ub[2], ub[3]));
    Some(s)
}

/// The theorems whose proof a check unfolded, as `TypeChecker::unfold_def` records them: (the declaration that is
/// being checked, the theorem). A thread checks one declaration at a time (tc.rs:941-942).
pub struct Unfolds {
    rows: Mutex<Vec<(usize, usize)>>,
}

impl Unfolds {
    pub fn new() -> Self {
        Unfolds { rows: Mutex::new(Vec::new()) }
    }

    pub fn note(&self, checked: usize, theorem: usize) {
        self.rows.lock().unwrap().push((checked, theorem));
    }

    /// per checked declaration, the theorems it unfolded, sorted and without repeats
    pub fn by_declar(&self, n: usize) -> Vec<Vec<usize>> {
        let mut out: Vec<Vec<usize>> = vec![Vec::new(); n];
        // a row of another export (unit tests check several in one process) is left out
        for (c, t) in self.rows.lock().unwrap().iter() {
            if let (Some(v), true) = (out.get_mut(*c), *t < n) {
                v.push(*t);
            }
        }
        for v in out.iter_mut() {
            v.sort_unstable();
            v.dedup();
        }
        out
    }

    pub fn len(&self) -> usize {
        self.rows.lock().unwrap().len()
    }

    /// Tests only: forget every row.
    #[cfg(test)]
    pub(crate) fn clear(&self) {
        self.rows.lock().unwrap().clear()
    }

    /// Tests only: how many times the check of `checked` noted an unfold of `theorem`, repeats included.
    #[cfg(test)]
    pub(crate) fn count(&self, checked: usize, theorem: usize) -> usize {
        self.rows.lock().unwrap().iter().filter(|r| **r == (checked, theorem)).count()
    }
}

// ------------------------------------------------------------------ the accepted set

/// What a record says, and what a skipped declaration carries into the next set unchanged.
#[derive(Clone, Debug, PartialEq)]
pub enum Record {
    /// `b KEYB [KEYA_T ...]`: checked with the unfold record on; the key A of each theorem the check unfolded (the
    /// list may be empty: the check unfolded no theorem).
    B(Vec<Dig>),
    /// `a KEYA`: no unfold data (a checker without the hook); the record applies only where key A is equal.
    A,
}

pub struct AcceptedSet {
    pub identity: String,
    /// key B -> unfolded theorems
    pub b: HashMap<Dig, Vec<Dig>>,
    /// key A of the records without unfold data
    pub a: std::collections::HashSet<Dig>,
}

/// The text form. Line 1: `declverdicts 3 <identity> <count> <sha256 of the record lines>`.
/// Each further line is `a KEYA` (`Record::A`), a digest of 256 bits as 64 hex digits. Only key A decides a skip;
/// a `b` line, or a set of another format, is refused.
impl AcceptedSet {
    pub fn read(path: &str, identity: &str) -> Result<Self, String> {
        let text = std::fs::read_to_string(path).map_err(|e| format!("{}: {}", path, e))?;
        let mut lines = text.lines();
        let head: Vec<&str> = lines.next().unwrap_or("").split(' ').collect();
        if head.len() != 5 || head[0] != "declverdicts" || head[1] != "3" {
            return Err("not an accepted set of format 3".into());
        }
        if head[2] != identity {
            return Err(format!("another checker wrote it: identity {} here, {} stored", identity, head[2]));
        }
        let want: usize = head[3].parse().map_err(|_| "unreadable count".to_string())?;
        let body = &text[text.find('\n').map(|i| i + 1).unwrap_or(text.len())..];
        let mut s = Sha256::new();
        s.write(body.as_bytes());
        let got = s.finish();
        let got_hex: String = got.iter().map(|b| format!("{:02x}", b)).collect();
        if got_hex != head[4] {
            return Err("the body does not match the sha256 in its header: truncated or changed".into());
        }
        let b = HashMap::new();
        let mut a = std::collections::HashSet::new();
        let mut count = 0usize;
        for line in lines {
            if line.is_empty() {
                continue;
            }
            count += 1;
            let mut it = line.split(' ');
            let kind = it.next().unwrap_or("");
            let key = unhex(it.next().unwrap_or("")).ok_or("unreadable key")?;
            match kind {
                "b" => return Err("a `b` record: only key A decides a skip".into()),
                "a" => {
                    if it.next().is_some() {
                        return Err("an `a` record holds one key".into());
                    }
                    a.insert(key);
                }
                _ => return Err(format!("unknown record kind {:?}", kind)),
            }
        }
        if count != want {
            return Err(format!("the header counts {} records, the body holds {}", want, count));
        }
        Ok(AcceptedSet { identity: identity.to_string(), b, a })
    }

    /// `records[i]` is `None` for a declaration that no record may stand for (not skippable). Returns the count.
    pub fn write(path: &str, identity: &str, keys: &Keys, records: &[Option<Record>]) -> Result<usize, String> {
        let mut lines: Vec<String> = Vec::new();
        for i in 0..keys.key_b.len() {
            match &records[i] {
                None => {}
                Some(Record::B(_)) => return Err("a `b` record cannot be written: only key A decides a skip".into()),
                Some(Record::A) => lines.push(format!("a {}", hex(&keys.key_a[i]))),
            }
        }
        lines.sort();
        lines.dedup();
        let count = lines.len();
        let mut body = String::new();
        for l in &lines {
            body.push_str(l);
            body.push('\n');
        }
        let mut s = Sha256::new();
        s.write(body.as_bytes());
        let sha: String = s.finish().iter().map(|b| format!("{:02x}", b)).collect();
        // written under another name and renamed, so that a run killed while writing leaves no set at `path`
        let tmp = format!("{}.tmp", path);
        std::fs::write(&tmp, format!("declverdicts 3 {} {} {}\n{}", identity, count, sha, body))
            .map_err(|e| format!("{}: {}", tmp, e))?;
        std::fs::rename(&tmp, path).map_err(|e| format!("{}: {}", path, e))?;
        Ok(count)
    }
}

/// The rule that decides a skip: a declaration may be skipped when the set holds its key A.
pub struct KeyASet;

impl KeyASet {
    pub fn of(_keys: &Keys) -> Self {
        KeyASet
    }

    /// The record under which declaration `i` may be skipped, if any: its key A, and nothing else.
    pub fn applies(&self, set: &AcceptedSet, keys: &Keys, i: usize) -> Option<Record> {
        if set.a.contains(&keys.key_a[i]) {
            return Some(Record::A);
        }
        None
    }
}

// ------------------------------------------------------------------ identity and the driver

pub fn sha256_hex(b: &[u8]) -> String {
    let mut s = Sha256::new();
    s.write(b);
    s.finish().iter().map(|x| format!("{:02x}", x)).collect()
}

/// The checker's identity: its own binary, and the configuration fields that can change a verdict. The stack size
/// is one: a check that runs out of stack ends the run, so a set written with a larger stack could stand for a check
/// that crashes with a smaller one. Paths, thread count and the printing options are left out: they change where the
/// output goes, never an acceptance.
pub fn identity(cfg: &crate::util::Config) -> String {
    let fields = format!(
        "permitted_axioms={:?};unpermitted_axiom_hard_error={};nat_extension={};string_extension={};unsafe_permit_all_axioms={};weaken={:?};stack_size_bytes={}",
        cfg.permitted_axioms, cfg.unpermitted_axiom_hard_error, cfg.nat_extension, cfg.string_extension,
        cfg.unsafe_permit_all_axioms, weakened(), cfg.stack_size_bytes
    );
    let files = match mapped_files_digest() {
        Ok(d) => d,
        // nothing that another run can match: the stored set is refused and every declaration is checked
        Err(why) => format!("unknown({}, pid {}, {:?})", why, std::process::id(), std::time::SystemTime::now()),
    };
    format!("nanoda-{}-{}", sha256_hex(files.as_bytes()), sha256_hex(fields.as_bytes()))
}

/// The identity covers every file that this process has mapped, the executable and each shared
/// library the loader brought in (for this nanoda: libc, libgcc_s and the loader), each by the SHA-256 of its
/// bytes read in 8 MiB pieces. The list comes from /proc/self/maps, so it names the copies that run, not files
/// elsewhere in the tree. A mapping of a deleted file, or an unreadable map, gives no identity at all.
/// DECLVERDICTS_WEAKEN=exe_only hashes the executable alone, as before (a control only).
pub fn mapped_files_digest() -> Result<String, String> {
    use std::io::Read;
    let mut files: Vec<String> = if weakened().as_deref() == Some("exe_only") {
        vec!["/proc/self/exe".to_string()]
    } else {
        let maps = std::fs::read_to_string("/proc/self/maps").map_err(|e| format!("/proc/self/maps: {}", e))?;
        let mut v = Vec::new();
        for l in maps.lines() {
            let parts: Vec<&str> = l.split_whitespace().collect();
            if parts.len() < 6 || !parts[5].starts_with('/') {
                continue;
            }
            let path = parts[5..].join(" ");
            if path.ends_with("(deleted)") {
                return Err(format!("a mapped file was deleted: {}", path));
            }
            v.push(path);
        }
        v
    };
    files.sort();
    files.dedup();
    if files.is_empty() {
        return Err("no mapped file".into());
    }
    let mut all = String::new();
    for f in &files {
        if weakened().as_deref() == Some("paths_only") {
            // a control only: the paths without the bytes, so a changed file at the same path is not seen
            all.push_str(&format!("- {}\n", f));
            continue;
        }
        let mut h = Sha256::new();
        let mut fh = std::fs::File::open(f).map_err(|e| format!("{}: {}", f, e))?;
        let mut buf = vec![0u8; 8 << 20];
        loop {
            let k = fh.read(&mut buf).map_err(|e| format!("{}: {}", f, e))?;
            if k == 0 {
                break;
            }
            h.write(&buf[..k]);
        }
        let d: String = h.finish().iter().map(|b| format!("{:02x}", b)).collect();
        all.push_str(&format!("{} {}\n", d, f));
    }
    if std::env::var("DECLVERDICTS_PRINT_FILES").is_ok() {
        print!("{}", all);
    }
    Ok(all)
}

/// May a stored record replace the check of this declaration? Inductive types, constructors, recursors and the
/// quotient are always checked: they are cheap, and their checks compare generated against given declarations.
pub fn skippable(d: &Declar<'_>) -> bool {
    matches!(d, Declar::Theorem { .. } | Declar::Definition { .. } | Declar::Opaque { .. } | Declar::Axiom { .. })
}

/// Shadow mode's findings, filled while the checks run.
pub struct Shadow {
    pub would_skip: Vec<bool>,
    pub names: Vec<String>,
    pub seconds_would_skip: Mutex<f64>,
    pub seconds_all: Mutex<f64>,
}

static SHADOW: OnceLock<Shadow> = OnceLock::new();

pub fn shadow() -> Option<&'static Shadow> {
    SHADOW.get()
}

/// Called around each check in shadow mode: `before` returns whether the set would skip `i`; `after` adds the time.
pub fn shadow_time(i: usize, seconds: f64) {
    if let Some(s) = SHADOW.get() {
        *s.seconds_all.lock().unwrap() += seconds;
        if s.would_skip[i] {
            *s.seconds_would_skip.lock().unwrap() += seconds;
        }
    }
}

/// Shadow mode: declarations whose fresh check rejected them, all and those the set would have skipped.
static REJECTED: [std::sync::atomic::AtomicU64; 2] =
    [std::sync::atomic::AtomicU64::new(0), std::sync::atomic::AtomicU64::new(0)];

/// A fresh check rejected a declaration. If the set would have skipped it, the key missed something the check read:
/// a disagreement, named here and counted in the report line that `run` prints before the run's nonzero exit.
pub fn shadow_rejected(i: usize) {
    use std::sync::atomic::Ordering::Relaxed;
    if let Some(s) = SHADOW.get() {
        REJECTED[0].fetch_add(1, Relaxed);
        if s.would_skip[i] {
            REJECTED[1].fetch_add(1, Relaxed);
            println!("declverdicts: DISAGREE {}: the stored set would skip it, the fresh check rejects it", s.names[i]);
        }
    }
}

/// What trusted code handed over, if anything: the identity it computed for this checker and the set file's SHA-256.
/// The checker only compares; a difference refuses the set.
fn handed_over(cfg: &crate::util::Config, ident: &str, path: &str) -> Result<(), String> {
    if let Some(x) = &cfg.expected_identity {
        if x != ident {
            return Err(format!("the grader computed identity {}, this process has {}", x, ident));
        }
    }
    if let Some(want) = &cfg.accepted_set_sha256 {
        let bytes = std::fs::read(path).map_err(|e| format!("{}: {}", path, e))?;
        let mut h = Sha256::new();
        h.write(&bytes);
        let got = hex(&h.finish());
        if &got != want {
            return Err(format!("the set's SHA-256 is {}, the grader handed over {}", got, want));
        }
    }
    Ok(())
}

/// The sample's seed and percent from the configuration; `Ok(None)` when neither is given. A bad value refuses the set.
fn sample_of(cfg: &crate::util::Config) -> Result<Option<(Dig, u64)>, String> {
    match (&cfg.sample_seed, &cfg.sample_percent) {
        (None, None) => Ok(None),
        (Some(s), Some(p)) => {
            let seed = s.as_str().and_then(unhex)
                .ok_or_else(|| format!("sample: sample_seed must be 64 hex digits, got {}", s))?;
            let pct = p.as_u64().filter(|k| *k <= 100)
                .ok_or_else(|| format!("sample: sample_percent must be an integer from 0 to 100, got {}", p))?;
            Ok(Some((seed, pct)))
        }
        _ => Err("sample: sample_seed and sample_percent go together".into()),
    }
}

/// The sample: a declaration that the set holds is checked anyway when the first 8 bytes of SHA-256(seed ++ key A),
/// read big-endian, are below `percent` * 2^64 / 100. The Lean checker computes the same (DeclKeys.sampled).
pub fn sampled(seed: &Dig, key_a: &Dig, percent: u64) -> bool {
    let mut h = Sha256::new();
    h.write(&seed[..]);
    h.write(&key_a[..]);
    let d = h.finish();
    let v = u64::from_be_bytes(d[..8].try_into().unwrap());
    (v as u128) * 100 < (percent as u128) << 64
}

/// Runs the checks of `e` under `mode` ("shadow" or "skip") and returns the report line. `ident` is the identity that
/// `main` computed before the export was read (`identity`).
/// Whether the run writes the measurement files `<out>.would-skip` and `<out>.unfolds` beside the set: only when
/// DECLVERDICTS_SIDE_FILES is set and not empty, never in a grade, which keeps a set only when its folder holds
/// the set alone.
fn side_files() -> bool {
    std::env::var_os("DECLVERDICTS_SIDE_FILES").is_some_and(|v| !v.is_empty())
}

pub fn run(e: &ExportFile<'_>, mode: &str, set_path: Option<&str>, out_path: Option<&str>, ident: &str) -> String {
    assert!(mode == "shadow" || mode == "skip", "decl_verdicts must be \"shadow\" or \"skip\"");
    start_recording();
    let ident = ident.to_string();
    let mut keys = keys_of(e);
    if let Some(g) = keys.graph.take() {
        start_trace(g, keys.names.clone());
    }
    memstat("keys.dropped");
    let key_as = KeyASet::of(&keys);
    let n = keys.key_b.len();
    if let Ok(dump) = std::env::var("DECLVERDICTS_DUMP_KEYS") {
        // controls only: every declaration's keys, to plant a record
        let text: String = (0..keys.key_b.len())
            .map(|i| format!("{}\t{}\t{}\n", keys.names[i], hex(&keys.key_a[i]), hex(&keys.key_b[i]))).collect();
        let _ = std::fs::write(dump, text);
    }
    let sample = sample_of(&e.config);
    let (set, set_state) = match set_path {
        None => (None, "not used (none given)".to_string()),
        Some(p) => match sample.clone().map(|_| ()).and_then(|_| handed_over(&e.config, &ident, p))
            .and_then(|_| AcceptedSet::read(p, &ident)) {
            Ok(s) => {
                let k = s.a.len() + s.b.len();
                (Some(s), format!("ok ({} keys)", k))
            }
            Err(why) => (None, format!("refused ({}): every declaration checked", why)),
        },
    };
    let mut would_skip = vec![false; n];
    let mut carried: Vec<Option<Record>> = vec![None; n];
    let skippable_at: Vec<bool> = e.declars.values().map(|d| skippable(d)).collect();
    let mut n_sampled = 0usize;
    if let Some(s) = &set {
        let smp = if mode == "skip" { sample.clone().ok().flatten() } else { None };
        for i in 0..n {
            if skippable_at[i] {
                carried[i] = key_as.applies(s, &keys, i);
                would_skip[i] = carried[i].is_some();
                // the sample: checked anyway, and recorded afresh (skip mode; shadow mode checks everything)
                if let (true, Some((seed, pct))) = (would_skip[i], &smp) {
                    if *pct > 0 && sampled(seed, &keys.key_a[i], *pct) {
                        would_skip[i] = false;
                        n_sampled += 1;
                    }
                }
            }
        }
    }
    let m = would_skip.iter().filter(|x| **x).count();
    if let (Some(p), true) = (out_path, side_files()) {
        let list: String = (0..n).filter(|i| would_skip[*i]).map(|i| format!("{}\n", keys.names[i])).collect();
        let _ = std::fs::write(format!("{}.would-skip", p), list);
    }
    let t = std::time::Instant::now();
    if mode == "shadow" {
        let _ = SHADOW.set(Shadow { would_skip: would_skip.clone(), names: keys.names.clone(),
                                    seconds_would_skip: Mutex::new(0.0),
                                    seconds_all: Mutex::new(0.0) });
        // a rejection ends the run with a nonzero exit, as without a set; first the count of the rejected
        // declarations that the set would have skipped (the disagreement count must be able to fail)
        if let Err(payload) = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| e.check_all_declars_with(None))) {
            use std::sync::atomic::Ordering::Relaxed;
            if let Some(r) = trace_report() {
                println!("{}", r);
            }
            println!("declverdicts: mode shadow{}, identity {}, set {}, REJECTED: the fresh checks rejected {} \
                      declaration(s); disagreements {} (rejected although the set would skip them), would skip {}",
                     weakened().map(|w| format!(" (KEY WEAKENED ON PURPOSE: {})", w)).unwrap_or_default(),
                     ident, set_state, REJECTED[0].load(Relaxed), REJECTED[1].load(Relaxed),
                     would_skip.iter().filter(|x| **x).count());
            std::panic::resume_unwind(payload)
        }
    } else {
        e.check_all_declars_with(Some(&would_skip));
    }
    let check_s = t.elapsed().as_secs_f64();
    memstat("checks.end");
    if let Some(r) = trace_report() {
        println!("{}", r);
    }
    let rec = recording().unwrap();
    let fresh = rec.by_declar(n);
    let mut out_records: Vec<Option<Record>> = Vec::with_capacity(n);
    // The declarations whose verdict did not come from the first plain pass within half of each of its limits
    // (`check_declar`): none of them is recorded, so the next run checks them again. A mark without a position
    // stands for every declaration.
    let mut unrecordable_at = vec![false; n];
    for m in e.unrecordable.lock().unwrap().iter() {
        match m {
            Some(p) if *p < n => unrecordable_at[*p] = true,
            _ => unrecordable_at.iter_mut().for_each(|u| *u = true),
        }
    }
    let mut not_recorded = 0usize;
    // DECLVERDICTS_WEAKEN=carry writes the fresh (empty) unfold list for a skipped declaration instead of its stored
    // record (a control only)
    let drop_carry = weakened().as_deref() == Some("carry");
    let mut disagree = 0usize;
    let mut theorem_checks = 0usize;
    for i in 0..n {
        let now: Vec<Dig> = {
            let mut v: Vec<Dig> = fresh[i].iter().map(|t| keys.key_a[*t]).collect();
            v.sort_unstable();
            v.dedup();
            v
        };
        let stored: Option<Vec<Dig>> = match &carried[i] {
            Some(Record::B(u)) => {
                let mut v = u.clone();
                v.sort_unstable();
                v.dedup();
                Some(v)
            }
            _ => None,
        };
        if !fresh[i].is_empty() {
            theorem_checks += 1;
        }
        // a record without unfold data (`a`) stands on key A alone: there is no list to compare
        if mode == "shadow" && would_skip[i] && carried[i] != Some(Record::A) && stored.as_ref() != Some(&now) {
            disagree += 1;
            println!("declverdicts: DISAGREE {}: the stored set would skip it, the fresh check unfolded other theorems",
                     keys.names[i]);
        }
        // A skipped declaration had no check, so the hook saw nothing; its record goes into the new
        // set unchanged. Only skippable declarations get records: nothing else may be skipped.
        out_records.push(if !skippable_at[i] {
            None
        } else if unrecordable_at[i] {
            not_recorded += 1;
            None
        } else if mode == "skip" && would_skip[i] && !drop_carry {
            carried[i].clone()
        } else {
            // only key A is recorded (`AcceptedSet`); `now` serves the shadow comparison above
            Some(Record::A)
        });
    }
    // The fresh unfold pairs by name, `checked<TAB>theorem` (for controls that pick a theorem that a check
    // unfolds). Printed names: for reading only, never for a decision.
    if let (Some(p), true) = (out_path, side_files()) {
        let mut text = String::new();
        for i in 0..n {
            for t in fresh[i].iter() {
                text.push_str(&format!("{}\t{}\n", keys.names[i], keys.names[*t]));
            }
        }
        let _ = std::fs::write(format!("{}.unfolds", p), text);
    }
    let written = match out_path {
        None => "not written".to_string(),
        // a failed write costs the next run its reuse, never this run its verdict
        Some(p) => match AcceptedSet::write(p, &ident, &keys, &out_records) {
            Ok(count) => format!("written to {} ({} keys)", p, count),
            Err(why) => format!("NOT written ({})", why),
        },
    };
    let (sk, sa) = match SHADOW.get() {
        Some(s) => (*s.seconds_would_skip.lock().unwrap(), *s.seconds_all.lock().unwrap()),
        None => (0.0, 0.0),
    };
    if mode == "shadow" {
        format!(
            "declverdicts: mode shadow{}, identity {}, set {}, checked now {}, accepted earlier 0, sampled 0, declarations {}, \
             skippable {}, would skip {} (check time {:.1} of {:.1} s), disagreements {}, theorem unfolds {} in {} checks, \
             blocks {}, forward references {}, env {}, keys {:.1} s, checks {:.1} s, not recorded {}, accepted set {}",
            weakened().map(|w| format!(" (KEY WEAKENED ON PURPOSE: {})", w)).unwrap_or_default(),
            ident, set_state, n, n, skippable_at.iter().filter(|x| **x).count(), m, sk, sa, disagree, rec.len(),
            theorem_checks, keys.blocks, keys.poisoned, &hex(&keys.env_fp)[..16], keys.seconds, check_s, not_recorded,
            written)
    } else {
        format!(
            "declverdicts: mode skip{}, identity {}, set {}, checked now {}, accepted earlier {}, sampled {}, theorem unfolds \
             {} in {} checks, blocks {}, forward references {}, env {}, keys {:.1} s, checks {:.1} s, not recorded {}, \
             accepted set {}",
            weakened().map(|w| format!(" (KEY WEAKENED ON PURPOSE: {})", w)).unwrap_or_default(),
            ident, set_state, n - m, m, n_sampled, rec.len(), theorem_checks, keys.blocks, keys.poisoned,
            &hex(&keys.env_fp)[..16], keys.seconds, check_s, not_recorded, written)
    }
}
