import AK3RestartFineSignature
import AK3RestartHeightOne

namespace AK3.RestartNearHeight
open AK3.RestartHeightOne (alpha beta)
open AK3.RestartFine.Signatures (Code key tuple)

def form (n s : ℤ) (w : Fin 10 → ℤ) : ℤ :=
  alpha n s*(w 0-w 1+n*(w 4+w 5-w 6)) +
    beta n s*(w 2+w 3-w 1-n*(w 7+w 8-w 9))

def balance (n s M : ℤ) (o : Fin 6 → ℤ) (c : Code) : ℤ :=
  form n s (fun i => if key M o i = c then 1 else 0)

def label (n s M : ℤ) (o : Fin 6 → ℤ) (c : Code) : ℤ :=
  if balance n s M o c < 0 then -1 else 1

theorem label_bound (n s M : ℤ) (o : Fin 6 → ℤ) (c : Code) :
    -1 ≤ label n s M o c ∧ label n s M o c ≤ 1 := by
  unfold label
  split <;> decide

def labels (n anchor M : ℤ) (o : Fin 6 → ℤ) : Fin 10 → ℤ :=
  fun i => label n anchor M o (key M o i)

def mass (n anchor s M : ℤ) (o : Fin 6 → ℤ) : ℤ :=
  form n s (labels n anchor M o)

theorem affine (n a d t : ℤ) (w : Fin 10 → ℤ) :
    form n (a+d*t) w = form n a w+t*(form n (a+d) w-form n a w) := by
  unfold form alpha beta
  ring

theorem mass_ray (n a d t M : ℤ) (o : Fin 6 → ℤ) (ht : 0 ≤ t)
    (baseMass : 5 ≤ mass n a a M o) (grow : mass n a a M o ≤ mass n a (a+d) M o) :
    5 ≤ mass n a (a+d*t) M o := by
  unfold mass at *
  rw [affine]
  have e := mul_nonneg ht (sub_nonneg.mpr grow)
  omega

theorem minus_down : ∀ b c d e f : Fin 2,
    5 ≤ mass (-1) (-2) (-2) 2 (tuple b c d e f) ∧
    mass (-1) (-2) (-2) 2 (tuple b c d e f) ≤ mass (-1) (-2) (-3) 2 (tuple b c d e f) := by
  decide +kernel
theorem minus_up : ∀ b c d e f : Fin 2,
    5 ≤ mass (-1) 3 3 2 (tuple b c d e f) ∧
    mass (-1) 3 3 2 (tuple b c d e f) ≤ mass (-1) 3 4 2 (tuple b c d e f) := by
  decide +kernel
theorem plus_down : ∀ b c d e f : Fin 2,
    5 ≤ mass 1 (-4) (-4) 2 (tuple b c d e f) ∧
    mass 1 (-4) (-4) 2 (tuple b c d e f) ≤ mass 1 (-4) (-5) 2 (tuple b c d e f) := by
  decide +kernel
theorem plus_up : ∀ b c d e f : Fin 2,
    5 ≤ mass 1 3 3 2 (tuple b c d e f) ∧
    mass 1 3 3 2 (tuple b c d e f) ≤ mass 1 3 4 2 (tuple b c d e f) := by
  decide +kernel

open Lean in
run_cmd do
  for d in [``label_bound,``mass_ray,``minus_down,``minus_up,``plus_down,``plus_up] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartNearHeight
