import AK3RestartSlotLedger
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Tactic.Ring

namespace AK3.RestartSlots

/-- Exact rational span of the three folded seed chains, on eight coordinates. -/
def InRationalSpan (edge : List Nat) (i j h : Nat) : Prop :=
  ∃ a b c : ℚ, ∀ k : Fin 8, (turn i j h k : ℚ) =
    a * (pushed edge seedU k : ℚ) + b * (pushed edge seedV k : ℚ) + c * (pushed edge seedW k : ℚ)

private theorem cast_dot (d v : Fin 8 → Int) :
    (dot (K := Int) d v : ℚ) = dot (fun k => (d k : ℚ)) (fun k => (v k : ℚ)) := by
  simp only [dot,Int.cast_add,Int.cast_mul]

private theorem dot_mix (d u v w : Fin 8 → ℚ) (a b c : ℚ) :
    dot d (fun k => a * u k + b * v k + c * w k) =
    a * dot d u + b * dot d v + c * dot d w := by
  unfold dot
  ring

/-- A checked integer annihilator excludes all rational coefficient vectors. -/
theorem certificate_rejects_span {edges : List Nat} {i j h : Nat} {d : List Int}
    (hcheck : rejects edges i j h d = true) : ¬ InRationalSpan edges i j h := by
  have checked : dot (coeff d) (pushed edges seedU) = 0 ∧
      dot (coeff d) (pushed edges seedV) = 0 ∧
      dot (coeff d) (pushed edges seedW) = 0 ∧ dot (coeff d) (turn i j h) ≠ 0 :=
    of_decide_eq_true hcheck
  obtain ⟨hu,hv,hw,hn⟩ := checked
  rintro ⟨a,b,c,he⟩
  let D : Fin 8 → ℚ := fun k => (coeff d k : ℚ)
  have zero (f : Fin 8 → Int) (hf : dot (coeff d) f = 0) :
      dot D (fun k => (f k : ℚ)) = 0 := by
    change dot (fun k => (coeff d k : ℚ)) _ = _
    simp only [← cast_dot,hf,Int.cast_zero]
  have eqFn : (fun k => (turn i j h k : ℚ)) =
      (fun k => a * (pushed edges seedU k : ℚ) + b * (pushed edges seedV k : ℚ) +
        c * (pushed edges seedW k : ℚ)) := funext he
  have ez : dot D (fun k => (turn i j h k : ℚ)) = 0 := by
    simp only [eqFn,dot_mix,zero _ hu,zero _ hv,zero _ hw,mul_zero,add_zero]
  change dot (fun k => (coeff d k : ℚ)) _ = _ at ez
  rw [← cast_dot] at ez
  exact hn (Int.cast_eq_zero.mp ez)

theorem not_span_of_key_in_inspected {edges : List Nat} {i j h : Nat}
    (hm : (edges,i,j,h) ∈ inspected.map caseKey) :
    ¬ InRationalSpan edges i j h := by
  obtain ⟨d,h⟩ := rejection_of_key_in_inspected hm
  exact certificate_rejects_span (d := d) h

theorem positive32_span : InRationalSpan identityEdges 1 2 3 := by
  refine ⟨1,0,0,?_⟩
  intro k
  simp [positive32_pushed k]

open Lean in
run_cmd do
  for n in [``certificate_rejects_span,``not_span_of_key_in_inspected,``positive32_span] do
    let used ← Lean.collectAxioms n
    unless used.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"

end AK3.RestartSlots
