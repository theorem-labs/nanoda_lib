import Lean
/-! `both`'s first conjunct compares two lists of 70,000 zeros built in two ways. Each step compares the two tails as
arguments of `List.cons` (`is_def_eq_app`), and records each equal pair of tails, so a checker that switches to the
closure of its equal pairs after 65,536 pairs (as theorem-labs/lean4 v4.36-machcsl-r24 does) switches before its
second conjunct. `off_by_one`'s second conjunct is false, and must still be refused after the switch. A chain of
`Nat.succ` would not do: both kernels compare `succ a =?= succ b` by `is_def_eq_offset`, which records no pair. -/
namespace ClosureSwitch

def f : Nat → List Nat
  | 0 => []
  | n + 1 => 0 :: f n

def g : Nat → List Nat
  | 0 => []
  | n + 1 => (0 + 0) :: g n

end ClosureSwitch

open Lean Meta in
/-- Adds `ClosureSwitch.<name> : f N = g N ∧ f N = g M := ⟨rfl, rfl⟩`, unchecked, for the exporter. -/
def addPair (name : Name) (n m : Nat) : MetaM Unit := do
  let list := mkApp (mkConst ``List [0]) (mkConst ``Nat)
  let eq (a b : Nat) := mkApp3 (mkConst ``Eq [1]) list
    (mkApp (mkConst ``ClosureSwitch.f) (mkRawNatLit a)) (mkApp (mkConst ``ClosureSwitch.g) (mkRawNatLit b))
  let refl (a : Nat) := mkApp2 (mkConst ``Eq.refl [1]) list (mkApp (mkConst ``ClosureSwitch.f) (mkRawNatLit a))
  let ty := mkApp2 (mkConst ``And) (eq n n) (eq n m)
  let val := mkApp4 (mkConst ``And.intro) (eq n n) (eq n m) (refl n) (refl n)
  addDecl (.thmDecl { name := `ClosureSwitch ++ name, levelParams := [], type := ty, value := val })

set_option debug.skipKernelTC true in
run_meta addPair `both 70000 70000

set_option debug.skipKernelTC true in
run_meta addPair `off_by_one 70000 70001
