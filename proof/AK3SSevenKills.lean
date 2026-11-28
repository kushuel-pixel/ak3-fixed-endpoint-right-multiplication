import AK3SSevenAllB

namespace AK3.SSeven
open Verify.AtomicSemantics FreeGroup MulOpposite
variable {G : Type} [Group G] (y u : G)
variable (Y : y^5=1) (U : u^5=1) (R : ∀ i, evaluate y u (relator i)=1)

theorem eq_one_from_fixes (w : Verify.F) (H : ∀ p, applyAction y u w p=p) :
    action y u w=1 := by
  exact unop_injective (Equiv.ext H)

include Y U in
theorem action_kills_r : action y u (mk rWord)=1 :=
  eq_one_from_fixes y u (mk rWord) fun (i,g) =>
    (apply_fast y u Y U rWord i g).trans (by rw [r_fast i]; simp [evaluate])

include Y U R in
theorem action_kills_b : action y u (mk bWord)=1 :=
  eq_one_from_fixes y u (mk bWord) fun (i,g) =>
    (apply_fast y u Y U bWord i g).trans (by rw [b_fast i]; simp only [based_dies y u Y U R i,mul_one])

open Lean in
run_cmd do
  for n in [``eq_one_from_fixes,``action_kills_r,``action_kills_b] do
    unless (← Lean.collectAxioms n).all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {n}"
end AK3.SSeven
