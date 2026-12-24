def f : Nat → Nat
  | 0 => 0
  | n + 1 => (f n).succ

def g : Nat → Nat
  | 0 => 0
  | n + 1 => (g n) + 1

set_option maxRecDepth 1500000 in
theorem deep : f 150000 = g 150000 := by decide +kernel
