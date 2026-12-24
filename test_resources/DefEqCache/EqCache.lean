import Lean

/-! Source of the exports in this directory. The theorems are added with `addDecl`, so that only
the kernel checks them.

    lean -o <out>/EqCache.olean EqCache.lean
    leanexport EqCache -- arrowsEq > arrows.export
    leanexport EqCache -- arrowsByRecEq > arrows_by_rec.export
    leanexport EqCache -- arrowsEqBad > arrows_bad.export
-/

open Lean

/-- `Nat` under another name: comparing it with `Nat` takes one unfolding. -/
def Nat' : Type := Nat

/-- `arrows (n + 1) t = arrows n t → arrows n t` and `arrows 0 t = t`. Both sides of each arrow
are the same object, so the term has only `n + 1` distinct nodes. Comparing `arrows n Nat` with
`arrows n Nat'` compares `arrows k Nat` with `arrows k Nat'` about `2 ^ (n - k)` times unless
each answer is remembered. -/
def arrows : Nat → Expr → Expr
  | 0, t => t
  | n + 1, t => let a := arrows n t; mkForall `x .default a a

/-- `Nat.rec (motive := fun _ => Type) t (fun _ T => T → T) n`: weak head reduction without
unfolding turns it into an arrow between two copies of the same term for `n - 1`. -/
def arrowsByRec (n : Nat) (t : Expr) : Expr :=
  let nat := mkConst ``Nat
  let type := mkSort Level.one
  mkAppN (mkConst ``Nat.rec [mkLevelSucc Level.one])
    #[mkLambda `k .default nat type, t,
      mkLambda `k .default nat (mkLambda `T .default type (mkForall `x .default (mkBVar 0) (mkBVar 1))),
      mkRawNatLit n]

/-- `@Eq Type a b` -/
def eqType (a b : Expr) : Expr := mkApp3 (mkConst ``Eq [mkLevelSucc Level.one]) (mkSort Level.one) a b

/-- `@rfl Type a` -/
def rflType (a : Expr) : Expr := mkApp2 (mkConst ``rfl [mkLevelSucc Level.one]) (mkSort Level.one) a

def addTheorem (name : Name) (type value : Expr) : CoreM Unit :=
  addDecl <| .thmDecl { name, levelParams := [], type, value }

run_meta do
  let a := arrows 64 (mkConst ``Nat)
  addTheorem `arrowsEq (eqType a (arrows 64 (mkConst ``Nat'))) (rflType a)

run_meta do
  let a := arrowsByRec 64 (mkConst ``Nat)
  addTheorem `arrowsByRecEq (eqType a (arrowsByRec 64 (mkConst ``Nat'))) (rflType a)

-- The control: `arrows 64 Nat = arrows 64 Nat' ∧ arrows 64 Nat = arrows 64 Bool`. The second
-- equation does not hold, and Lean's kernel rejects the proof; the equalities that the first one
-- records must not decide the second. The kernel check is skipped here only so that the
-- declaration can be exported.
set_option debug.skipKernelTC true in
run_meta do
  let a := arrows 64 (mkConst ``Nat)
  let p := eqType a (arrows 64 (mkConst ``Nat'))
  let q := eqType a (arrows 64 (mkConst ``Bool))
  addTheorem `arrowsEqBad (mkApp2 (mkConst ``And) p q)
    (mkApp4 (mkConst ``And.intro) p q (rflType a) (rflType a))
