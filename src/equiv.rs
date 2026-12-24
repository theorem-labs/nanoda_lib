//! The union-find closure of successful `def_eq` queries that theorem-labs/lean4 v4.36-machcsl-r24 uses while checking
//! a definition, theorem or opaque constant (`equiv_manager` and `type_checker::switch_to_closure` of its
//! type_checker.cpp): a checker starts on the pair cache and moves to the closure once the pair cache holds at least
//! `SWITCH_MIN_PAIRS` pairs and `SWITCH_CORE_PER_PAIR` x pairs >= its entries into `decide_def_eq` (`is_def_eq_core`).
//! It merges only pairs that `def_eq` found equal, and the checker of an inductive type never switches, as in that fork.
use crate::expr::Expr;
use crate::util::{new_fx_hash_map, ExprPtr, FxHashMap, SortedPair, TcCtx};

#[cfg(test)]
thread_local! {
    /// The control build of the closure tests: an inductive check uses the closure from its first query.
    pub(crate) static IN_INDUCTIVE_CHECKS: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

pub(crate) const SWITCH_MIN_PAIRS: usize = 65536;
pub(crate) const SWITCH_CORE_PER_PAIR: u64 = 64;

pub(crate) struct Equiv<'t> {
    parent: Vec<u32>,
    rank: Vec<u32>,
    node: FxHashMap<ExprPtr<'t>, u32>,
}

impl<'t> Equiv<'t> {
    pub(crate) fn new() -> Self { Self { parent: Vec::new(), rank: Vec::new(), node: new_fx_hash_map() } }

    fn find(&self, mut n: u32) -> u32 {
        while self.parent[n as usize] != n {
            n = self.parent[n as usize];
        }
        n
    }

    fn to_node(&mut self, e: ExprPtr<'t>) -> u32 {
        if let Some(n) = self.node.get(&e) {
            return *n
        }
        let n = u32::try_from(self.parent.len()).unwrap();
        self.parent.push(n);
        self.rank.push(0);
        self.node.insert(e, n);
        n
    }

    fn same_class(&self, a: ExprPtr<'t>, b: ExprPtr<'t>) -> bool {
        match (self.node.get(&a), self.node.get(&b)) {
            (Some(x), Some(y)) => self.find(*x) == self.find(*y),
            _ => false,
        }
    }

    fn join(&mut self, a: ExprPtr<'t>, b: ExprPtr<'t>) {
        let (x, y) = (self.to_node(a), self.to_node(b));
        let (x, y) = (self.find(x), self.find(y));
        if x == y {
            return
        }
        let (rx, ry) = (self.rank[x as usize], self.rank[y as usize]);
        if rx < ry {
            self.parent[x as usize] = y;
        } else if rx > ry {
            self.parent[y as usize] = x;
        } else {
            self.parent[y as usize] = x;
            self.rank[x as usize] += 1;
        }
    }

    pub(crate) fn add(&mut self, a: ExprPtr<'t>, b: ExprPtr<'t>) {
        if a != b {
            self.join(a, b)
        }
    }

    /// Whether `a` and `b` are equal up to binder names and the classes of their subterms, as `equiv_manager::is_equiv`
    /// walks them; a pair it finds equal joins its classes.
    pub(crate) fn is_equiv(&mut self, ctx: &TcCtx<'t, '_>, a: ExprPtr<'t>, b: ExprPtr<'t>) -> bool {
        let mut todo = vec![(a, b)];
        let mut seen = crate::util::new_fx_hash_set::<SortedPair<'t>>();
        while let Some((x, y)) = todo.pop() {
            if x == y || self.same_class(x, y) || !seen.insert(SortedPair::new(x, y)) {
                continue
            }
            match (ctx.read_expr(x), ctx.read_expr(y)) {
                (Expr::App { fun: f, arg: p, .. }, Expr::App { fun: g, arg: q, .. }) => {
                    todo.push((f, g));
                    todo.push((p, q));
                }
                (Expr::Lambda { binder_type: s, body: c, .. }, Expr::Lambda { binder_type: t, body: d, .. })
                | (Expr::Pi { binder_type: s, body: c, .. }, Expr::Pi { binder_type: t, body: d, .. }) => {
                    todo.push((s, t));
                    todo.push((c, d));
                }
                (
                    Expr::Let { binder_type: s, val: v, body: c, nondep: n, .. },
                    Expr::Let { binder_type: t, val: w, body: d, nondep: m, .. },
                ) if n == m => {
                    todo.push((s, t));
                    todo.push((v, w));
                    todo.push((c, d));
                }
                (Expr::Proj { ty_name: p, idx: i, structure: s, .. }, Expr::Proj { ty_name: q, idx: j, structure: t, .. })
                    if p == q && i == j => todo.push((s, t)),
                (Expr::Local { id: i, binder_type: s, .. }, Expr::Local { id: j, binder_type: t, .. }) if i == j =>
                    todo.push((s, t)),
                _ => return false,
            }
        }
        self.join(a, b);
        true
    }
}
