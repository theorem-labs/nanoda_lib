import Lean

/-! Source of the exports in this directory. The theorems are added with `addDecl`, so that only
the kernel checks them; the elaborator could otherwise reduce `countDown` while unifying.

    lean -o <out>/AppHeads.olean AppHeads.lean
    leanexport AppHeads -- headsDiffer > heads_differ.export
    leanexport AppHeads -- headsDifferNat > heads_differ_nat.export
-/

open Lean

/-- A structure with no fields: any two of its elements are definitionally equal. -/
structure Tag : Type

/-- `Nat.rec (motive := fun _ => Nat) 0 (fun _ ih => ih) n`. Its value is `0`, but reducing it
takes `n` recursor steps, each one nested in the one before. -/
def countDown (n : Nat) : Expr :=
  let nat := mkConst ``Nat
  mkAppN (mkConst ``Nat.rec [Level.one])
    #[mkLambda `k .default nat nat, mkRawNatLit 0,
      mkLambda `k .default nat (mkLambda `ih .default nat (mkBVar 0)), mkRawNatLit n]

/-- Adds `name : ∀ (f g : Nat → α), lhs = rhs := fun f g => @rfl α lhs`; in `lhs` and `rhs`,
`f` is the bound variable 1 and `g` the bound variable 0. -/
def addRflOverFunctions (name : Name) (α lhs rhs : Expr) : CoreM Unit := do
  let fn := mkForall `k .default (mkConst ``Nat) α
  let overFG (bind : Name → BinderInfo → Expr → Expr → Expr) (e : Expr) :=
    bind `f .default fn (bind `g .default fn e)
  addDecl <| .thmDecl {
    name, levelParams := []
    type := overFG mkForall (mkApp3 (mkConst ``Eq [Level.one]) α lhs rhs)
    value := overFG mkLambda (mkApp2 (mkConst ``rfl [Level.one]) α lhs) }

-- `f (countDown 1000000) = g 0` for `f g : Nat → Tag`. The heads `f` and `g` differ, so the two
-- applications are not congruent; the equation holds because `Tag` has no fields. Lean's kernel
-- compares the heads first and so never reduces `countDown 1000000`.
run_meta do
  let lhs := mkApp (mkBVar 1) (countDown 1000000)
  addRflOverFunctions `headsDiffer (mkConst ``Tag) lhs (mkApp (mkBVar 0) (mkRawNatLit 0))

-- The control: `f 0 = g 0` for `f g : Nat → Nat` does not hold, and Lean's kernel rejects it.
-- The kernel check is skipped here only so that the declaration can be exported.
set_option debug.skipKernelTC true in
run_meta do
  let lhs := mkApp (mkBVar 1) (mkRawNatLit 0)
  addRflOverFunctions `headsDifferNat (mkConst ``Nat) lhs (mkApp (mkBVar 0) (mkRawNatLit 0))
