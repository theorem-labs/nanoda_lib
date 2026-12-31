/-! Three kernel shapes for nanoda's report fixtures: a nested inductive, a mutual inductive block, a quotient.
The exports were made with the v4.36-machcsl-r24 toolchain (lean githash 2a14131a): `lean -o Shapes.olean Shapes.lean`,
then, with `LEAN_PATH` holding its `lib/lean` and this directory, `leanexport Shapes -- Tree > nested.ndjson`,
`leanexport Shapes -- Even > mutual.ndjson` and `leanexport Shapes -- quotUse > quot.ndjson`.
serial.json and parallel.json beside them are the configuration production runs the checker with (the grader's:
`nat_extension` and `string_extension` true, `unpermitted_axiom_hard_error` false): a real export holds Nat literals,
which the default configuration refuses. -/
inductive Tree where
  | node : List Tree → Tree

mutual
  inductive Even : Nat → Prop
    | zero : Even 0
    | succ : Odd n → Even (n + 1)
  inductive Odd : Nat → Prop
    | succ : Even n → Odd (n + 1)
end

def quotUse (q : Quot (fun _ _ : Nat => True)) : Nat :=
  Quot.lift (fun _ => 0) (fun _ _ _ => rfl) q
