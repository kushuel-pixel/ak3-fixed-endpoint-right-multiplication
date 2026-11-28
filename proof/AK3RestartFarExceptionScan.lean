import AK3RestartFineSignature

namespace AK3.RestartFarException
open AK3.RestartFine.Signatures (Code key tuple)

def form (w : Fin 10 → ℤ) : ℤ :=
  w 1 - w 2 - w 3 + 2*w 7 + 2*w 8 - 2*w 9

def balance (o : Fin 6 → ℤ) (c : Code) : ℤ :=
  form (fun i => if key 3 o i = c then 1 else 0)

def label (o : Fin 6 → ℤ) (c : Code) : ℤ :=
  if balance o c < 0 then -1 else 1

theorem label_bound (o : Fin 6 → ℤ) (c : Code) :
    -1 ≤ label o c ∧ label o c ≤ 1 := by
  unfold label
  split <;> decide

def mass (o : Fin 6 → ℤ) : ℤ :=
  form (fun i => label o (key 3 o i))

theorem mod3_all : ∀ b c d e f : Fin 3, 5 ≤ mass (tuple b c d e f) := by
  decide +kernel

open Lean in
run_cmd do
  for d in [``label_bound,``mod3_all] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartFarException
