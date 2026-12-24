import Lean
/-! Three Booleans that `def_eq` relates without transitivity: `a ≡ b` by proof irrelevance, `b ≡ c` by reducing
`Acc.rec`, and `a ≢ c`, since `a` is stuck on an opaque proof. `I`'s recursor names their types in its minor premises.
-/
namespace ClosureInd

def step (x : Bool) (n : Nat) (ih : (m : Nat) → m < n → Bool) : Bool :=
  match n with
  | 0 => x
  | k + 1 => ih k (Nat.lt_succ_self k)

def run (x : Bool) (n : Nat) (h : Acc (· < ·) n) : Bool :=
  Acc.rec (fun m _ => step x m) h

opaque acc1 : Acc (· < ·) 1 := Nat.lt_wfRel.wf.apply 1

def a (x : Bool) := run x 1 acc1
def b (x : Bool) := run x 1 (Acc.intro 1 fun _ => Acc.inv acc1)
def c (x : Bool) := run x 0 (Acc.inv acc1 (Nat.lt_succ_self 0))

inductive T : Bool → Type

inductive I : Type
  | mk1 : T (a true) → I
  | mk2 : T (b true) → I
  | mk3 : T (a true) → I

end ClosureInd

open Lean Meta in
/-- Adds `ClosureInd.<name> : T (<l> true) = T (<r> true) := rfl`, checked by the kernel alone. -/
def addRefl (name l r : Name) : MetaM Unit := do
  let t (n : Name) := mkApp (mkConst ``ClosureInd.T) (mkApp (mkConst n) (mkConst ``Bool.true))
  let ty := mkApp3 (mkConst ``Eq [Level.succ Level.one]) (mkSort Level.one) (t l) (t r)
  let val := mkApp2 (mkConst ``Eq.refl [Level.succ Level.one]) (mkSort Level.one) (t l)
  addDecl (.thmDecl { name := `ClosureInd ++ name, levelParams := [], type := ty, value := val })

run_meta addRefl `a_b ``ClosureInd.a ``ClosureInd.b
run_meta addRefl `b_c ``ClosureInd.b ``ClosureInd.c

