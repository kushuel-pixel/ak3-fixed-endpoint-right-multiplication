import AK3EOverlapSourceSigned

namespace AK3.ESymbolic.Overlap
open Verify.AtomicSemantics (Letter Word)
open AK3.Terminal.SPSM.E3Graph
open Long
open AK3.ESignedLoops
open AK3.EUniqueBridge
open FreeGroup (invRev)

theorem opposed_not_signed (σ : Fin 2 → Bool) {w} (O : Opposed w) : ¬ Signed σ w := by
  rintro H
  obtain ⟨a,ha,hb⟩ := O
  have H1 := H a ha
  have H2 := H (flip a) hb
  change (!a.2)=σ a.1 at H2
  rw [←H1] at H2
  have impossible : ∀ b : Bool, (!b) ≠ b := by decide +kernel
  exact impossible _ H2

theorem not_signed_inverse {w : Word} (H : ∀ σ, ¬ Signed σ w)
    (σ : Fin 2 → Bool) : ¬ Signed σ (invRev w) := by
  intro h
  apply H (fun i=> !(σ i))
  intro a ha
  have b := h _ (Switch.inverse_letter_mem ha)
  change (!a.2)=σ a.1 at b
  change a.2 = !(σ a.1)
  rw [←b]
  simp

theorem not_signed_rotation {p q : Word} (H : ∀ σ, ¬ Signed σ (p++q))
    (σ : Fin 2 → Bool) : ¬ Signed σ (q++p) := by
  intro h
  apply H σ
  intro a ha
  exact h a (List.mem_append.mpr (List.mem_append.mp ha).symm)

/-- The three exhibited circuit labels of a theta splice fail every signed
choice if the two original cycles fail and one complement has opposite letters.
This checks the literal labels; no claim that an arbitrary conjugate pair
has such an immersed theta chart. -/
theorem three_circuit_labels {overlap a b : Word}
    (A : Opposed a) (B : ∀ σ, ¬ Signed σ (overlap++b)) :
    ∀ σ, ¬ Signed σ (overlap++a) ∧ ¬ Signed σ (overlap++b) ∧ ¬ Signed σ (a++invRev b) := by
  intro σ
  have left : Opposed (overlap++a) := factor_opposed ⟨overlap,[],by simp⟩ A
  have outer : Opposed (a++invRev b) := factor_opposed ⟨[],invRev b,by simp⟩ A
  exact ⟨opposed_not_signed σ left,B σ,opposed_not_signed σ outer⟩

theorem exposed_chart_labels {f n L s t u v r p q m overlap a b}
    (hL : Legal f n L) (U : UniqueStart (graph hL) m) (neq : s≠t)
    (left : (graph hL).walk s overlap=some u) (right : (graph hL).walk t overlap=some v)
    (j : Short.PetalStart) (sg : Bool)
    (exposed : overlap++a=p++m++Short.period j sg++q)
    (otherNonempty : overlap++b≠[])
    (otherLoop : (graph hL).walk r (overlap++b)=some r) :
    (0 < a.length ∧ Factor (Short.period j sg) a) ∧
    ∀ σ, ¬ Signed σ (overlap++a) ∧ ¬ Signed σ (overlap++b) ∧ ¬ Signed σ (a++invRev b) := by
  obtain ⟨lengthP,factorP,op⟩ := exposed_petal_residual U neq left right j sg exposed
  exact ⟨⟨lengthP,factorP⟩,
    three_circuit_labels op (fun σ signed => actual_long_noSigned hL σ r _ otherNonempty signed otherLoop)⟩

open Lean in
run_cmd do
  for d in [``opposed_not_signed,``not_signed_inverse,``not_signed_rotation,
      ``three_circuit_labels,``exposed_chart_labels] do
    unless (← Lean.collectAxioms d).all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {d}"
end AK3.ESymbolic.Overlap
