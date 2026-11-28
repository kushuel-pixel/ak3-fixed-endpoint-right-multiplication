import AK3RestartFineGeometry
import Mathlib.Data.Fintype.Basic

namespace AK3.RestartFine.Signatures
open AK3.RestartFine

abbrev Code := ℤ × ℤ

def key (M : ℤ) (o : Fin 6 → ℤ) (i : Fin 10) : Code :=
  ((o (depLine i) + depTime i) % M, (o (arrLine i) + arrTime i) % M)

def form (n : ℤ) (w : Fin 10 → ℤ) : ℤ :=
  w 0 - 2*w 1 + w 2 + w 3 + n*(w 4 + w 5 - w 6 - w 7 - w 8 + w 9)

def balance (n M : ℤ) (o : Fin 6 → ℤ) (c : Code) : ℤ :=
  form n (fun i => if key M o i = c then 1 else 0)

def label (n M : ℤ) (o : Fin 6 → ℤ) (c : Code) : ℤ :=
  if balance n M o c < 0 then -1 else 1

theorem label_bound (n M : ℤ) (o : Fin 6 → ℤ) (c : Code) :
    -1 ≤ label n M o c ∧ label n M o c ≤ 1 := by
  unfold label
  split <;> decide

def mass (n M : ℤ) (o : Fin 6 → ℤ) : ℤ :=
  form n (fun i => label n M o (key M o i))

def tuple {K : Nat} (b c d e f : Fin K) : Fin 6 → ℤ :=
  ![0, b.val, c.val, d.val, e.val, f.val]

theorem mod4_first0 : ∀ c d e f : Fin 4,
    5 ≤ mass 1 4 (tuple (0 : Fin 4) c d e f) ∨ (c=3 ∧ d=0 ∧ e=0 ∧ f=1) := by
  decide +kernel

open Lean in
run_cmd do
  let used ← Lean.collectAxioms ``mod4_first0
  unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
    throwError m!"Unexpected axioms: {used}"
end AK3.RestartFine.Signatures
