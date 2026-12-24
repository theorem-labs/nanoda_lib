import Lean
/-! `both`'s first conjunct makes about 70,000 equal pairs, enough for a checker that switches to the closure of its
equal pairs after 65,536 (as theorem-labs/lean4 v4.36-machcsl-r24 does) to switch before its second conjunct.
`off_by_one`'s second conjunct is false, and must still be refused after the switch. -/
namespace ClosureSwitch

def f : Nat → Nat
  | 0 => 0
  | n + 1 => (f n).succ

def g : Nat → Nat
  | 0 => 0
  | n + 1 => (g n) + 1

end ClosureSwitch

open Lean Meta in
/-- Adds `ClosureSwitch.<name> : f N = g N ∧ f N = g M := ⟨rfl, rfl⟩`, unchecked, for the exporter. -/
def addPair (name : Name) (n m : Nat) : MetaM Unit := do
  let eq (a b : Nat) := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat)
    (mkApp (mkConst ``ClosureSwitch.f) (mkRawNatLit a)) (mkApp (mkConst ``ClosureSwitch.g) (mkRawNatLit b))
  let refl (a : Nat) := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkApp (mkConst ``ClosureSwitch.f) (mkRawNatLit a))
  let ty := mkApp2 (mkConst ``And) (eq n n) (eq n m)
  let val := mkApp4 (mkConst ``And.intro) (eq n n) (eq n m) (refl n) (refl n)
  addDecl (.thmDecl { name := `ClosureSwitch ++ name, levelParams := [], type := ty, value := val })

set_option debug.skipKernelTC true in
run_meta addPair `both 70000 70000

set_option debug.skipKernelTC true in
run_meta addPair `off_by_one 70000 70001
