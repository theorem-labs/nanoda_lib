//! Declaration verdicts: a key for each declaration, the set of declarations that a run accepted, and the comparison
//! that shadow mode prints. Nothing here changes a verdict: `ExportFile::check_declar` decides that, as before.
//!
//! The key holds what a check of the declaration reads:
//!
//!   content(d)  every field of the declaration, where each name, level and expression is replaced by its own
//!               content digest, so the export's numbering does not enter the key.
//!   env         the digests of the constants that the kernel looks up by name (PRIMS), which a declaration's own
//!               syntax does not have to name.
//!   key_a(d)    H(env, content(d), key_a of every constant that d uses): the full closure.
//!
//! A set holds the key A of each declaration that a run of this checker accepted. A declaration of another export
//! whose key A is in the set may be left unchecked.
//!
//! An inductive type, its constructors and its recursors are separate declarations in nanoda, and nanoda checks
//! each of them; they are separate records here. The whole-export work (the parse, the axiom audit, the recursor
//! and constructor tests in `check_declar_once`) always runs.
//!
//! There are no keys, so that every declaration is checked, for the members of an inductive block whose closures would
//! digest more than `BLOCK_CAP` dependencies, or would take the sum of the blocks with keys past `BLOCKS_CAP`; and for
//! the whole export where a constant that the kernel reads by name (PRIMS) has no key or is a forward reference,
//! since every key holds the fingerprint of those constants.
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

/// The dependencies that the closures of one inductive block digest (its members times its dependencies outside the
/// block), and of all blocks of an export together, at most: past them, no keys (see the blocks in `keys_of`).
pub const BLOCK_CAP: u64 = 1 << 24;
pub const BLOCKS_CAP: u64 = 1 << 28;

/// Test builds only: caps that replace `BLOCK_CAP` and `BLOCKS_CAP`, so that a test reaches them with a small export.
#[cfg(test)]
pub static TEST_CAPS: Mutex<Option<(u64, u64)>> = Mutex::new(None);

/// `BLOCK_CAP` and `BLOCKS_CAP`; the controls build reads DECLVERDICTS_BLOCK_CAP and DECLVERDICTS_BLOCKS_CAP in their
/// place, where they are set.
fn caps() -> (u64, u64) {
    #[cfg(test)]
    if let Some(c) = *TEST_CAPS.lock().unwrap_or_else(|e| e.into_inner()) {
        return c;
    }
    let cap = |var: &str, cap: u64| controls_var(var).and_then(|v| v.parse().ok()).unwrap_or(cap);
    (cap("DECLVERDICTS_BLOCK_CAP", BLOCK_CAP), cap("DECLVERDICTS_BLOCKS_CAP", BLOCKS_CAP))
}

// ------------------------------------------------------------------ the keys of one export

pub struct Keys {
    /// one entry per declaration, in the order of `ExportFile::declars`
    pub key_a: Vec<Dig>,
    pub names: Vec<String>,
    pub by_name: HashMap<String, usize>,
    pub env_fp: Dig,
    pub prims_absent: Vec<&'static str>,
    /// inductive blocks of more than one declaration, each one unit
    pub blocks: usize,
    /// the blocks among them without keys: past `BLOCK_CAP`, or that would take the blocks' sum past `BLOCKS_CAP`
    pub capped: usize,
    /// declarations with a dependency at or after their unit's position, and their dependents: checked again
    pub poisoned: usize,
    /// declarations that name a constant without a declaration, and their dependents: no key, checked again
    pub no_key: usize,
    /// per declaration: the key comes from this run's nonce (a forward reference or no key), so it is never recorded
    pub from_nonce: Vec<bool>,
    pub seconds: f64,
    /// DECLVERDICTS_TRACE only: what each key hashes, for the read trace's assertion (`Graph`)
    pub graph: Option<Graph>,
}

/// What the keys hash, kept for the read trace (DECLVERDICTS_TRACE): for each declaration, the parts (`PART_*`) that
/// its content digest hashes, set at the hash calls themselves; the dependencies after the block merge; each
/// declaration's unit (the first member of its block, or itself); the primitives found.
pub struct Graph {
    pub content_parts: Vec<u8>,
    pub deps: Vec<Vec<u32>>,
    pub unit: Vec<u32>,
    pub prims: Vec<u32>,
    pub poisoned: Vec<bool>,
    pub skippable: Vec<bool>,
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

/// Controls only, built only with the cargo feature `controls`: each value of DECLVERDICTS_WEAKEN below (block,
/// printed_prims, exe_only, paths_only) makes the key or the identity miss something that a check reads, so that a
/// test can show that shadow mode reports a disagreement. The report line names the weakening. A build without the
/// feature, the one a grade runs, never reads the variable.
#[cfg(feature = "controls")]
pub fn weakened() -> Option<String> {
    std::env::var("DECLVERDICTS_WEAKEN").ok().filter(|v| !v.is_empty())
}

/// Without the cargo feature `controls`: no weakening, whatever the environment holds.
#[cfg(not(feature = "controls"))]
pub fn weakened() -> Option<String> {
    None
}

/// A variable that only the controls build (cargo feature `controls`) reads, for tests and measurements: the build
/// that a grade runs never reads it, and the code behind it is left out there.
fn controls_var(name: &str) -> Option<String> {
    if cfg!(feature = "controls") {
        std::env::var(name).ok().filter(|v| !v.is_empty())
    } else {
        None
    }
}

/// DECLVERDICTS_MEMSTAT=1 (measurement only, controls build): resident memory at each phase, from /proc/self/status.
pub fn memstat(tag: &str) {
    if controls_var("DECLVERDICTS_MEMSTAT").is_some() {
        let s = std::fs::read_to_string("/proc/self/status").unwrap_or_default();
        let f = |k: &str| s.lines().find(|l| l.starts_with(k)).map(|l| l[k.len()..].trim().to_string()).unwrap_or_default();
        static T0: OnceLock<std::time::Instant> = OnceLock::new();
        let t = T0.get_or_init(std::time::Instant::now).elapsed().as_secs_f64();
        eprintln!("declverdicts: mem {} at {:.1} s VmRSS {} VmHWM {}", tag, t, f("VmRSS:"), f("VmHWM:"));
    }
}

/// The keys of every declaration of `e`, or why there are none: a constant that the kernel reads by name has no key
/// or is a forward reference (every key holds the fingerprint of those constants).
pub fn keys_of(e: &ExportFile<'_>) -> Result<Keys, String> {
    let t0 = std::time::Instant::now();
    memstat("keys.start");
    let mut b = Build { e, nd: Vec::new(), ld: Vec::new(), ed: Vec::new() };
    b.digest_all();
    if controls_var("DECLVERDICTS_MEMSTAT").is_some() {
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
    let mut deps: Vec<Vec<usize>> = Vec::with_capacity(n);
    // a declaration that names a constant without a declaration in the export has no key: its key would not change
    // with what that name later stands for (and the kernel refuses it in any case)
    let mut no_key: Vec<bool> = Vec::with_capacity(n);
    let mut names: Vec<String> = Vec::with_capacity(n);
    // the parts each digest hashes (PART_*), set beside each hash call below; the read trace checks reads against them
    let mut content_parts: Vec<u8> = Vec::with_capacity(n);
    for (_, d) in e.declars.iter() {
        let info = d.info();
        let uparams = e.dag.uparams.get_index(info.uparams.idx()).cloned().unwrap();
        // refs: what the declaration names
        gen += 1;
        let mut refs: Vec<u32> = Vec::new();
        walk_refs(e, info.ty.idx(), &mut stamp, gen, &mut stack, &mut refs);
        let mut h = Hasher::new(decl_tag(d));
        h.dig(&b.nd[info.name.idx()]).num(uparams.len() as u64);
        for l in uparams.iter() {
            h.dig(&b.ld[l.idx()]);
        }
        h.dig(&b.ed[info.ty.idx()]);
        let mut cp: u8 = PART_HEAD;
        match d {
            Declar::Theorem { val, .. } | Declar::Opaque { val, .. } => {
                h.dig(&b.ed[val.idx()]);
                cp |= PART_VALUE;
                walk_refs(e, val.idx(), &mut stamp, gen, &mut stack, &mut refs);
            }
            Declar::Definition { val, hint, .. } => {
                h.dig(&b.ed[val.idx()]).num(hint_code(*hint));
                cp |= PART_VALUE | PART_HINT;
                walk_refs(e, val.idx(), &mut stamp, gen, &mut stack, &mut refs);
            }
            Declar::Axiom { .. } | Declar::Quot { .. } => {}
            Declar::Inductive(i) => {
                for (tag, arr) in [(b"ind.all\0", &i.all_ind_names), (b"ind.ctor", &i.all_ctor_names)] {
                    h.bytes(tag).num(arr.len() as u64);
                    for nm in arr.iter() {
                        h.dig(&b.nd[nm.idx()]);
                    }
                }
                h.num(i.is_recursive as u64).num(i.is_nested as u64).num(i.num_params as u64).num(i.num_indices as u64);
                cp |= PART_RULE;
            }
            Declar::Constructor(c) => {
                h.dig(&b.nd[c.inductive_name.idx()]).num(c.ctor_idx as u64).num(c.num_params as u64)
                    .num(c.num_fields as u64);
                refs.push(c.inductive_name.idx() as u32);
                cp |= PART_RULE;
            }
            Declar::Recursor(r) => {
                h.num(r.all_inductives.len() as u64);
                for nm in r.all_inductives.iter() {
                    h.dig(&b.nd[nm.idx()]);
                    refs.push(nm.idx() as u32);
                }
                h.num(r.num_params as u64).num(r.num_indices as u64).num(r.num_motives as u64)
                    .num(r.num_minors as u64).num(r.is_k as u64).num(r.rec_rules.len() as u64);
                for rule in r.rec_rules.iter() {
                    h.dig(&b.nd[rule.ctor_name.idx()]).num(rule.ctor_telescope_size_wo_params as u64)
                        .dig(&b.ed[rule.val.idx()]);
                    refs.push(rule.ctor_name.idx() as u32);
                    walk_refs(e, rule.val.idx(), &mut stamp, gen, &mut stack, &mut refs);
                }
                cp |= PART_RULE;
            }
        }
        content.push(h.out());
        content_parts.push(cp);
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
        no_key.push(refs.iter().any(|x| !name_to_decl.contains_key(x)));
        deps.push(resolve(refs, me));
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
    // the blocks in the order of their first positions, so that the sum below, and with it every key, does not
    // depend on the order of a hash map
    let mut roots: Vec<usize> = members.keys().copied().collect();
    roots.sort_unstable();
    let (mut blocks, mut capped) = (0usize, 0usize);
    // DECLVERDICTS_WEAKEN=block: each member keeps only its own content (a control only)
    let drop_blocks = weakened().as_deref() == Some("block");
    let (block_cap, blocks_cap) = caps();
    // the dependencies that the closures of the blocks with keys digest, so far
    let mut spent = 0u64;
    // One list of dependencies outside the block for each block with keys: its members read it (`block_of`) in place
    // of lists of their own. `seen[p] == r`: p is already in the list of block r.
    let mut lists: Vec<Vec<usize>> = Vec::new();
    let mut block_of: Vec<u32> = vec![u32::MAX; n];
    let mut seen: Vec<usize> = vec![usize::MAX; n];
    // the largest members, outside dependencies and product of a block, and the sum of the products (DECLVERDICTS_STATS)
    let mut st = [0u64; 4];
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
    for r in roots {
        let ms = &members[&r];
        if ms.len() < 2 || drop_blocks {
            continue;
        }
        blocks += 1;
        let k = ms.len() as u64;
        // the block's digest holds every member's content: one member without a key leaves the block without keys
        let mut bad = ms.iter().any(|&m| no_key[m]);
        // The members' dependencies outside the block, each once. Every member's closure digests all of them, so the
        // block has no keys where members x dependencies pass BLOCK_CAP, or would take the blocks' sum past
        // BLOCKS_CAP (the collection stops at the first).
        let mut v: Vec<usize> = Vec::new();
        let mut over = false;
        for &m in ms {
            if bad || over {
                break;
            }
            for &p in &deps[m] {
                if root[p] != r && seen[p] != r {
                    seen[p] = r;
                    v.push(p);
                }
            }
            over = k * v.len() as u64 > block_cap;
        }
        let work = k * v.len() as u64;
        st = [st[0].max(k), st[1].max(v.len() as u64), st[2].max(work), st[3] + work];
        if !bad && (over || work > blocks_cap - spent) {
            bad = true;
            capped += 1;
        }
        // a member reads the block's list, or none: nothing reads the dependencies of a declaration without a key
        for &m in ms {
            deps[m] = Vec::new();
        }
        if bad {
            for &m in ms {
                no_key[m] = true;
            }
            continue;
        }
        spent += work;
        v.sort_unstable();
        let block = digest_of(b"block", &ms.iter().map(|&m| content[m]).collect());
        for &m in ms {
            let mut h = Hasher::new(b"member");
            h.dig(&block).dig(&content[m]);
            content[m] = h.out();
            block_of[m] = lists.len() as u32;
        }
        lists.push(v);
    }
    drop(seen);
    if controls_var("DECLVERDICTS_STATS").is_some() {
        eprintln!("declverdicts: blocks {}, over the caps {}, largest members {}, largest outside {}, largest product {}, \
                   products {}", blocks, capped, st[0], st[1], st[2], st[3]);
    }
    let dep_list = |i: usize| -> &[usize] {
        if block_of[i] == u32::MAX { &deps[i] } else { &lists[block_of[i] as usize] }
    };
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
        let d = dep_list(i);
        // no key where a dependency has none (it came earlier, or is a forward reference, poisoned below)
        if !no_key[i] && d.iter().any(|&j| no_key[j]) {
            no_key[i] = true;
        }
        if no_key[i] {
            full[i] = poison(b"poison-full", i);
            continue;
        }
        if drop_blocks {
            let mut ds: Vec<Dig> = d.iter().map(|&j| if j < i { full[j] } else { by_name_only(j) }).collect();
            ds.sort_unstable();
            let mut h = Hasher::new(b"full");
            h.dig(&content[i]).num(ds.len() as u64);
            for d in &ds {
                h.dig(d);
            }
            full[i] = h.out();
            continue;
        }
        if d.iter().any(|&j| j >= first || poisoned[j]) {
            poisoned[i] = true;
            full[i] = poison(b"poison-full", i);
            continue;
        }
        let mut ds: Vec<Dig> = d.iter().map(|&j| full[j]).collect();
        ds.sort_unstable();
        let mut h = Hasher::new(b"full");
        h.dig(&content[i]).num(ds.len() as u64);
        for d in &ds {
            h.dig(d);
        }
        full[i] = h.out();
    }
    let n_poisoned = poisoned.iter().filter(|x| **x).count();
    // from here on a declaration without a key is treated as a poisoned one: a key from the nonce, never skipped,
    // never recorded; the report counts the two apart
    let n_no_key = no_key.iter().filter(|x| **x).count();
    for i in 0..n {
        poisoned[i] |= no_key[i];
    }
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
            // every key holds this fingerprint: a constant here with a key from this run's nonce would put the nonce
            // in every key, so the export has no keys at all
            Some(i) if no_key[i] => return Err(format!("the kernel constant {} has no key", prim)),
            Some(i) if poisoned[i] => return Err(format!("the kernel constant {} is a forward reference", prim)),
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
    for i in 0..n {
        if poisoned[i] {
            key_a.push(poison(b"poison-keyA", i));
            continue;
        }
        let mut h = Hasher::new(b"keyA");
        h.dig(&env_fp).dig(&full[i]);
        key_a.push(h.out());
    }
    memstat("keys.end");
    let graph = if trace_on() {
        Some(Graph {
            content_parts,
            // a member of a block with keys reads the block's list
            deps: (0..n).map(|i| dep_list(i).iter().map(|&j| j as u32).collect()).collect(),
            // under the block fault each member is a unit of its own, as its key then is
            unit: (0..n).map(|i| if drop_blocks { i as u32 } else { root[i] as u32 }).collect(),
            prims: prims_found,
            poisoned: poisoned.clone(),
            skippable: e.declars.values().map(|d| skippable(d)).collect(),
        })
    } else {
        None
    };
    Ok(Keys { key_a, names, by_name, env_fp, prims_absent, blocks, capped, poisoned: n_poisoned, no_key: n_no_key,
              from_nonce: poisoned, seconds: t0.elapsed().as_secs_f64(), graph })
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

// ------------------------------------------------------------------ the declaration each thread checks

use std::cell::Cell;
use std::sync::OnceLock;

thread_local! {
    /// the declaration that this thread checks now, as a position in `ExportFile::declars` (the read trace only)
    static CURRENT: Cell<usize> = const { Cell::new(usize::MAX) };
}

/// `ExportFile::check_at` calls this with the position of the declaration it is about to check.
pub fn set_current(i: usize) {
    if trace_on() {
        CURRENT.with(|c| c.set(i));
        READS.with(|r| r.borrow_mut().clear());
    }
}

// ------------------------------------------------------------------ the read trace
//
// DECLVERDICTS_TRACE=1 (measurement only): every read of the environment by a check is noted with the part it read
// (Env, env.rs: get_old_declar, the inductive accessors, get_declar_val; TypeChecker::get_applied_def for a hint).
// After each check of a skippable declaration d, each read is tested against what d's key A hashes: the content of
// d's unit and of everything reachable from it by dependencies, and the content closure of the kernel's primitives
// (the environment fingerprint). The parts each digest hashes are flags set beside the hash calls in `keys_of`, so
// a key that leaves a part out (a fault) shows up as an uncovered read.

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
    std::sync::LazyLock::new(|| controls_var("DECLVERDICTS_TRACE").is_some());

pub fn trace_on() -> bool {
    *TRACE_ON
}

thread_local! {
    /// the current check's reads: entry position -> parts read
    static READS: std::cell::RefCell<FxHashMap<u32, u8>> = std::cell::RefCell::new(new_fx_hash_map());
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
    env_unit: Vec<bool>,
    traced: std::sync::atomic::AtomicU64,
    asserted: std::sync::atomic::AtomicU64,
    reads: [std::sync::atomic::AtomicU64; 4],
    own: std::sync::atomic::AtomicU64,
    by_env: std::sync::atomic::AtomicU64,
    temp: std::sync::atomic::AtomicU64,
    unc_a: [std::sync::atomic::AtomicU64; 4],
    decls_a: std::sync::atomic::AtomicU64,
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
    for i in 0..n {
        let u = g.unit[i] as usize;
        for &j in &g.deps[i] {
            let v = g.unit[j as usize];
            if v as usize != u {
                unit_deps[u].push(v);
            }
        }
    }
    for v in unit_deps.iter_mut() {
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
        g, names, unit_deps, env_unit,
        traced: z(), asserted: z(), reads: [z(), z(), z(), z()], own: z(), by_env: z(), temp: z(),
        unc_a: [z(), z(), z(), z()], decls_a: z(),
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
    // key A: the content closure of d's unit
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
    if left.is_empty() {
        return;
    }
    c.decls_a.fetch_add(1, Relaxed);
    for &(_, bit) in &left {
        c.unc_a[part_slot(bit)].fetch_add(1, Relaxed);
    }
    let mut ex = c.examples.lock().unwrap();
    for &(n, bit) in left.iter().take(3) {
        if ex.len() < 40 {
            ex.push(format!("declverdicts: UNCOVERED keyA {} reads the {} of {}", c.names[d], part_name(bit),
                            c.names[n as usize]));
        }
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
         key A uncovered {} in {} declarations (type {}, value {}, hint {}, rules {})",
        weakened().map(|w| format!(" (KEY WEAKENED ON PURPOSE: {})", w)).unwrap_or_default(),
        c.traced.load(Relaxed), c.asserted.load(Relaxed), total, r[0], r[1], r[2], r[3],
        c.own.load(Relaxed), c.by_env.load(Relaxed), c.temp.load(Relaxed),
        ua.iter().sum::<u64>(), c.decls_a.load(Relaxed), ua[0], ua[1], ua[2], ua[3]));
    Some(s)
}

// ------------------------------------------------------------------ the accepted set

pub struct AcceptedSet {
    pub identity: String,
    /// the key A of each declaration that the run accepted
    pub a: std::collections::HashSet<Dig>,
}

/// The text form. Line 1: `declverdicts 3 <identity> <count> <sha256 of the record lines>`.
/// Each further line is `a KEYA`, a digest of 256 bits as 64 hex digits. A line of another kind (the `b` lines of
/// format 2), or a set of another format, is refused.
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
        Ok(AcceptedSet { identity: identity.to_string(), a })
    }

    /// Writes the key A of each declaration `i` with `recorded[i]`. Returns the count.
    pub fn write(path: &str, identity: &str, keys: &Keys, recorded: &[bool]) -> Result<usize, String> {
        let mut lines: Vec<String> = Vec::new();
        for i in 0..keys.key_a.len() {
            if recorded[i] {
                lines.push(format!("a {}", hex(&keys.key_a[i])));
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
    if controls_var("DECLVERDICTS_PRINT_FILES").is_some() {
        print!("{}", all);
    }
    Ok(all)
}

/// May a stored record replace the check of this declaration? Inductive types, constructors, recursors and the
/// quotient are always checked: they are cheap, and their checks compare generated against given declarations.
pub fn skippable(d: &Declar<'_>) -> bool {
    matches!(d, Declar::Theorem { .. } | Declar::Definition { .. } | Declar::Opaque { .. } | Declar::Axiom { .. })
}

/// The watch of one run with `decl_verdicts`, filled while the checks run: the declarations whose key the set holds
/// and that this run checks anyway (in shadow mode every one, in skip mode the sample), their check time, and the
/// rejections.
pub struct Shadow {
    pub watch: Vec<bool>,
    pub names: Vec<String>,
    pub seconds_watched: Mutex<f64>,
    pub seconds_all: Mutex<f64>,
    /// declarations whose fresh check rejected them: all, and the watched ones (the disagreements)
    pub rejected: [std::sync::atomic::AtomicU64; 2],
    /// the rejections that were a stop on a limit of the runtime (`is_limit`): never a disagreement
    pub limited: std::sync::atomic::AtomicU64,
}

/// Sets the watch of `e`'s checks (`ExportFile::watch`): `run` sets it before the checks and clears it after them.
fn set_shadow(e: &ExportFile<'_>, s: Option<std::sync::Arc<Shadow>>) {
    *e.watch.write().unwrap_or_else(|e| e.into_inner()) = s;
}

impl Shadow {
    /// Adds one check's time.
    pub fn time(&self, i: usize, seconds: f64) {
        *self.seconds_all.lock().unwrap_or_else(|e| e.into_inner()) += seconds;
        if self.watch[i] {
            *self.seconds_watched.lock().unwrap_or_else(|e| e.into_inner()) += seconds;
        }
    }

    /// A fresh check rejected declaration `i`. If the set holds its key, the key missed something the check read: a
    /// disagreement, named here (in Rust's escaped form) and counted in report.json. A stop on a limit of the runtime
    /// (`limit`, see `is_limit`) says nothing about the declaration: it is counted apart and is no disagreement.
    pub fn rejected(&self, i: usize, limit: bool) {
        use std::sync::atomic::Ordering::Relaxed;
        self.rejected[0].fetch_add(1, Relaxed);
        if limit {
            self.limited.fetch_add(1, Relaxed);
        } else if self.watch[i] {
            self.rejected[1].fetch_add(1, Relaxed);
            println!("declverdicts: DISAGREE {:?}: the set holds its key, the fresh check rejects it", self.names[i]);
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

/// Whether the run writes the measurement file `<out>.would-skip` beside the set: only in the controls build with
/// DECLVERDICTS_SIDE_FILES set, never in a grade, which keeps a set only when its folder holds the set and
/// report.json alone.
fn side_files() -> bool {
    controls_var("DECLVERDICTS_SIDE_FILES").is_some()
}

/// The text of a panic's payload.
fn panic_text(p: &(dyn std::any::Any + Send)) -> String {
    p.downcast_ref::<&str>().map(|s| s.to_string()).or_else(|| p.downcast_ref::<String>().cloned())
        .unwrap_or_else(|| "a panic without text".into())
}

/// Whether the panic that ended a check is a stop on a limit of nanoda's runtime, not a refusal: its whole message
/// is that of a full table of expressions (util.rs, "index N exceeds 31-bit capacity") or of an arithmetic overflow
/// (core's "attempt to add with overflow" and the like; Cargo.toml turns overflow checks on). Such a stop ends the run
/// as before, but it says nothing about the declaration.
pub fn is_limit(p: &(dyn std::any::Any + Send)) -> bool {
    if p.is::<crate::util::pass::LimitReached>() {
        return true;
    }
    let t = match (p.downcast_ref::<&str>(), p.downcast_ref::<String>()) {
        (Some(s), _) => *s,
        (None, Some(s)) => s.as_str(),
        (None, None) => return false,
    };
    let capacity = t.strip_prefix("index ").is_some_and(|r| {
        let d = r.bytes().take_while(u8::is_ascii_digit).count();
        d > 0 && matches!(&r[d..], " exceeds 31-bit capacity" | " exceeds arena capacity")
    });
    let overflow = t.strip_prefix("attempt to ").and_then(|r| r.strip_suffix(" with overflow")).is_some_and(|op| {
        matches!(op, "add" | "subtract" | "multiply" | "divide" | "calculate the remainder" | "negate" | "shift left"
                     | "shift right")
    });
    capacity || overflow
}

/// Test builds only: the check of the declaration of this name, in a run with `decl_verdicts`, panics with this
/// message (`ExportFile::check_at`), so that a test can stop a check as a limit of the runtime would.
#[cfg(test)]
pub static PLANT: Mutex<Option<(String, String)>> = Mutex::new(None);

#[cfg(test)]
pub fn planted(s: &Shadow, i: usize) {
    let plant = PLANT.lock().unwrap_or_else(|e| e.into_inner()).clone();
    if let Some((name, message)) = plant {
        if s.names.get(i) == Some(&name) {
            panic!("{}", message);
        }
    }
}

/// Each line of ours is one line: an error's text or a path can hold a line break. This replaces each line break
/// by a space.
fn one_line(s: String) -> String {
    if s.contains('\n') { s.replace('\n', " ") } else { s }
}

/// Controls build only: DECLVERDICTS_FAULT=keys, set or plan makes that part of the reuse panic, so that a test can
/// show that the verdict does not change.
fn fault(part: &str) {
    if controls_var("DECLVERDICTS_FAULT").as_deref() == Some(part) {
        panic!("declverdicts: a fault planted in {} (DECLVERDICTS_FAULT)", part);
    }
}

/// Writes `report` to `report.json` in the folder of `out_path` (`accepted_out`), as `report.json.tmp` and then
/// renamed. A failure is said on stderr and changes nothing else.
fn write_report(out_path: Option<&str>, report: &serde_json::Value) {
    let Some(p) = out_path else { return };
    let dir = std::path::Path::new(p).parent().filter(|d| !d.as_os_str().is_empty()).unwrap_or(std::path::Path::new("."));
    let (tmp, path) = (dir.join("report.json.tmp"), dir.join("report.json"));
    if let Err(e) = std::fs::write(&tmp, format!("{}\n", report)).and_then(|_| std::fs::rename(&tmp, &path)) {
        eprintln!("{}", one_line(format!("declverdicts: report not written ({}: {})", path.display(), e)));
    }
}

/// Runs the checks of `e` under `mode` ("shadow" or "skip") and returns the line for people. `ident` is the identity
/// that `main` computed before the export was read (`identity`). The counts go to `report.json` beside `out_path`
/// (`write_report`): kind, version, mode, identity, set (ok, refused or not used), set_why, set_keys, checked_now,
/// accepted_earlier, sampled, rejected, disagreements, would_skip (shadow mode), not_recorded, written, written_keys,
/// keys (ok or none), keys_why, no_key, plan (ok or failed), plan_why, verdict (accepted or rejected); no names.
///
/// The verdict is that of the checks: the keys, the set and the plan run under `catch_unwind`, and a panic there
/// leaves this run without keys or with the empty plan (every declaration checked, none watched, no set written).
/// A rejection ends the run as without `decl_verdicts` (the panic goes on), after the report.
pub fn run(e: &ExportFile<'_>, mode: &str, set_path: Option<&str>, out_path: Option<&str>, ident: &str) -> String {
    use std::panic::{catch_unwind, resume_unwind, AssertUnwindSafe};
    use std::sync::atomic::Ordering::Relaxed;
    assert!(mode == "shadow" || mode == "skip", "decl_verdicts must be \"shadow\" or \"skip\"");
    let ident = ident.to_string();
    let n = e.declars.len();
    let skippable_at: Vec<bool> = e.declars.values().map(|d| skippable(d)).collect();
    let (keys, keys_why) = match catch_unwind(AssertUnwindSafe(|| {
        fault("keys");
        let mut k = keys_of(e)?;
        if let Some(g) = k.graph.take() {
            start_trace(g, k.names.clone());
        }
        Ok::<Keys, String>(k)
    })) {
        Ok(Ok(k)) if k.key_a.len() == n => (Some(k), String::new()),
        Ok(Ok(k)) => (None, format!("{} keys for {} declarations", k.key_a.len(), n)),
        Ok(Err(why)) => (None, why),
        Err(p) => (None, panic_text(&*p)),
    };
    memstat("keys.dropped");
    if let (Some(k), Some(dump)) = (&keys, controls_var("DECLVERDICTS_DUMP_KEYS")) {
        // controls only: every declaration's key, to plant a record
        let text: String = (0..n).map(|i| format!("{}\t{}\n", k.names[i], hex(&k.key_a[i]))).collect();
        let _ = std::fs::write(dump, text);
    }
    let sample = sample_of(&e.config);
    let read = |p: &str| -> Result<AcceptedSet, String> {
        fault("set");
        sample.clone()?;
        handed_over(&e.config, &ident, p)?;
        AcceptedSet::read(p, &ident)
    };
    let (set, set_state, set_why) = match set_path {
        None => (None, "not used", "none given".to_string()),
        Some(p) => match catch_unwind(AssertUnwindSafe(|| read(p))) {
            Ok(Ok(s)) => (Some(s), "ok", String::new()),
            Ok(Err(why)) => (None, "refused", why),
            Err(pl) => (None, "refused", panic_text(&*pl)),
        },
    };
    let set_keys = set.as_ref().map(|s| s.a.len()).unwrap_or(0);
    // The plan: `skip`, the declarations this run leaves unchecked (skip mode), and `watch`, those whose key the set
    // holds that it checks anyway: every one in shadow mode, the sample in skip mode.
    let planned = catch_unwind(AssertUnwindSafe(|| {
        fault("plan");
        let (mut skip, mut watch, mut n_sampled) = (vec![false; n], vec![false; n], 0usize);
        if let (Some(s), Some(k)) = (&set, &keys) {
            let smp = if mode == "skip" { sample.clone().ok().flatten() } else { None };
            for i in 0..n {
                if skippable_at[i] && !k.from_nonce[i] && s.a.contains(&k.key_a[i]) {
                    if mode == "shadow" {
                        watch[i] = true;
                    } else if smp.as_ref().is_some_and(|(seed, pct)| *pct > 0 && sampled(seed, &k.key_a[i], *pct)) {
                        watch[i] = true;
                        n_sampled += 1;
                    } else {
                        skip[i] = true;
                    }
                }
            }
        }
        (skip, watch, n_sampled)
    }));
    let (skip, watch, n_sampled, plan_why) = match planned {
        Ok((s, w, k)) => (s, w, k, None),
        Err(p) => (vec![false; n], vec![false; n], 0, Some(panic_text(&*p))),
    };
    let m = skip.iter().filter(|x| **x).count();
    let hits = watch.iter().filter(|x| **x).count();
    let would_skip = if mode == "shadow" { hits } else { 0 };
    if let (Some(p), true, Some(k)) = (out_path, side_files(), &keys) {
        let would = if mode == "shadow" { &watch } else { &skip };
        let list: String = (0..n).filter(|i| would[*i]).map(|i| format!("{}\n", k.names[i])).collect();
        let _ = std::fs::write(format!("{}.would-skip", p), list);
    }
    let shadow = std::sync::Arc::new(Shadow {
        watch,
        names: keys.as_ref().map(|k| k.names.clone()).unwrap_or_default(),
        seconds_watched: Mutex::new(0.0),
        seconds_all: Mutex::new(0.0),
        rejected: [std::sync::atomic::AtomicU64::new(0), std::sync::atomic::AtomicU64::new(0)],
        limited: std::sync::atomic::AtomicU64::new(0),
    });
    set_shadow(e, Some(shadow.clone()));
    let report = |counts: serde_json::Value| -> serde_json::Value {
        let mut r = serde_json::json!({
            "kind": "declverdicts", "version": "1", "mode": mode, "identity": ident, "set": set_state,
            "set_why": set_why, "set_keys": set_keys, "sampled": n_sampled,
            "rejected": shadow.rejected[0].load(Relaxed), "disagreements": shadow.rejected[1].load(Relaxed),
            "would_skip": would_skip, "keys": if keys.is_some() { "ok" } else { "none" }, "keys_why": keys_why,
            "no_key": keys.as_ref().map(|k| k.no_key).unwrap_or(0),
            "plan": if plan_why.is_some() { "failed" } else { "ok" }, "plan_why": plan_why.clone().unwrap_or_default(),
        });
        if let (Some(o), Some(c)) = (r.as_object_mut(), counts.as_object()) {
            o.extend(c.clone());
        }
        r
    };
    let set_text = match set_state {
        "ok" => format!("ok ({} keys)", set_keys),
        "refused" => format!("refused ({}): every declaration checked", set_why),
        _ => "not used (none given)".to_string(),
    };
    let weak = weakened().map(|w| format!(" (KEY WEAKENED ON PURPOSE: {})", w)).unwrap_or_default();
    let t = std::time::Instant::now();
    let checked = catch_unwind(AssertUnwindSafe(|| e.check_all_declars_with(if mode == "skip" { Some(&skip) } else { None })));
    set_shadow(e, None);
    if let Err(payload) = checked {
        if let Some(r) = trace_report() {
            println!("{}", r);
        }
        let (rej, lim, dis) =
            (shadow.rejected[0].load(Relaxed), shadow.limited.load(Relaxed), shadow.rejected[1].load(Relaxed));
        println!("{}", one_line(format!(
            "declverdicts: mode {}{}, identity {}, set {}, REJECTED: the fresh checks rejected {} declaration(s), {} of \
             them on a limit of the runtime; disagreements {} (rejected although the set holds their key), would skip \
             {}, sampled {}", mode, weak, ident, set_text, rej, lim, dis, would_skip, n_sampled)));
        write_report(out_path, &report(serde_json::json!({
            "checked_now": if mode == "skip" { n - m } else { n }, "accepted_earlier": if mode == "skip" { m } else { 0 },
            "not_recorded": 0, "written": false, "written_keys": 0, "verdict": "rejected" })));
        resume_unwind(payload)
    }
    let check_s = t.elapsed().as_secs_f64();
    memstat("checks.end");
    if let Some(r) = trace_report() {
        println!("{}", r);
    }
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
    // Only skippable declarations with a key of their own are recorded: nothing else may be skipped. A declaration
    // that skip mode left unchecked keeps its record (the set held its key A); it had no check, so no mark.
    let (written, wrote, written_keys, not_recorded) = match &keys {
        None => (format!("not written (no keys: {})", keys_why), false, 0, 0),
        Some(k) => {
            let recorded: Vec<bool> = (0..n).map(|i| skippable_at[i] && !unrecordable_at[i] && !k.from_nonce[i]).collect();
            let not_recorded = (0..n).filter(|&i| skippable_at[i] && (unrecordable_at[i] || k.from_nonce[i])).count();
            match out_path {
                None => ("not written".to_string(), false, 0, not_recorded),
                // a failed write costs the next run its reuse, never this run its verdict
                Some(p) => match AcceptedSet::write(p, &ident, k, &recorded) {
                    Ok(count) => (format!("written to {} ({} keys)", p, count), true, count, not_recorded),
                    Err(why) => (format!("NOT written ({})", why), false, 0, not_recorded),
                },
            }
        }
    };
    write_report(out_path, &report(serde_json::json!({
        "checked_now": if mode == "skip" { n - m } else { n }, "accepted_earlier": if mode == "skip" { m } else { 0 },
        "not_recorded": not_recorded, "written": wrote, "written_keys": written_keys, "verdict": "accepted" })));
    let (sk, sa) = (*shadow.seconds_watched.lock().unwrap_or_else(|e| e.into_inner()),
                    *shadow.seconds_all.lock().unwrap_or_else(|e| e.into_inner()));
    let key_text = match &keys {
        Some(k) => format!("blocks {} ({} past the caps), forward references {}, no key {}, env {}, keys {:.1} s",
                           k.blocks, k.capped, k.poisoned, k.no_key, &hex(&k.env_fp)[..16], k.seconds),
        None => format!("no keys ({}): every declaration checked", keys_why),
    };
    let plan_text = plan_why.map(|w| format!(", plan failed ({}): every declaration checked", w)).unwrap_or_default();
    let dis = shadow.rejected[1].load(Relaxed);
    one_line(if mode == "shadow" {
        format!(
            "declverdicts: mode shadow{}, identity {}, set {}, checked now {}, accepted earlier 0, sampled 0, declarations {}, \
             skippable {}, would skip {} (check time {:.1} of {:.1} s), disagreements {}, {}{}, checks {:.1} s, \
             not recorded {}, accepted set {}",
            weak, ident, set_text, n, n, skippable_at.iter().filter(|x| **x).count(), hits, sk, sa, dis, key_text,
            plan_text, check_s, not_recorded, written)
    } else {
        format!(
            "declverdicts: mode skip{}, identity {}, set {}, checked now {}, accepted earlier {}, sampled {}, \
             disagreements {}, {}{}, checks {:.1} s, not recorded {}, accepted set {}",
            weak, ident, set_text, n - m, m, n_sampled, dis, key_text, plan_text, check_s, not_recorded, written)
    })
}
