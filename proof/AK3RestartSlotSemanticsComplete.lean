import AK3RestartSlotPortAdapter
import AK3RestartSlotComplete

namespace AK3.RestartSlots

/-- Retarget any fixed band to the first occurrence of its quotient edge. -/
theorem representativeForBand (edge : List Nat) (a : Nat) :
    a < 8 → ∃ u ∈ representativeBands edge, tag edge u = tag edge a := by
  induction a using Nat.strongRecOn with
  | _ a ih =>
    intro ha
    by_cases existsEarlier : ∃ b < a, tag edge b = tag edge a
    · obtain ⟨b,hb,he⟩ := existsEarlier
      obtain ⟨u,hu,e⟩ := ih b hb (lt_trans hb ha)
      exact ⟨u,hu,e.trans he⟩
    · have notEarlier : (List.range a).any (fun t => tag edge a == tag edge t) = false := by
        cases he : (List.range a).any (fun t => tag edge a == tag edge t) with
        | false => rfl
        | true =>
          obtain ⟨b,hb,hbe⟩ := List.any_eq_true.mp he
          exact (existsEarlier ⟨b,List.mem_range.mp hb,(beq_iff_eq.mp hbe).symm⟩).elim
      exact ⟨a,List.mem_filter.mpr ⟨List.mem_range.mpr ha,by simp [notEarlier]⟩,rfl⟩

private theorem turn_model_transport {edge : List Nat} {line : Nat → Nat} {f3 f4 : Nat → Int}
    {i j h a b c : Nat} {p q : Int}
    (po : PortModel 3 0 edge line f3) (pi : PortModel 4 1 edge line f4)
    (hi : i < 8) (hj : j < 8) (hh : h < 8)
    (ha : a < 8) (hb : b < 8) (hc : c < 8)
    (ea : tag edge a = tag edge i) (eb : tag edge b = tag edge j) (ec : tag edge c = tag edge h)
    (t : TurnModel line f3 f4 i j h p q) : TurnModel line f3 f4 a b c p q := by
  have ao := (po a ha i hi).mp ea
  have ai := (pi a ha i hi).mp ea
  have bo := (po b hb j hj).mp eb
  have bi := (pi b hb j hj).mp eb
  have co := (po c hc h hh).mp ec
  have ci := (pi c hc h hh).mp ec
  exact ⟨ai.1.trans (t.1.trans bo.1.symm),bi.1.trans (t.2.1.trans ci.1.symm),
    co.1.trans (t.2.2.1.trans ao.1.symm), (ci.2.sub bi.2).trans t.2.2.2.1,
    (ao.2.sub co.2).trans t.2.2.2.2⟩

/-- No rational chain witness can realize a (3,1) turn in any valid abstract slot assignment.
The edge indices are canonical, but the three actual bands need not be first occurrences. -/
theorem abstractSlots_no_span31 {edge : List Nat} {line : Nat → Nat} {f3 f4 : Nat → Int}
    {i j h : Nat}
    (l : edge.length = 8) (rgs : Rgs 0 edge)
    (po : PortModel 3 0 edge line f3) (pi : PortModel 4 1 edge line f4)
    (hi : i < 8) (hj : j < 8) (hh : h < 8)
    (hn₁ : tag edge h ≠ tag edge i) (hn₂ : tag edge h ≠ tag edge j)
    (t : TurnModel line f3 f4 i j h 3 1) :
    ¬ InRationalSpan edge (tag edge i) (tag edge j) (tag edge h) := by
  obtain ⟨a,ha,ea⟩ := representativeForBand edge i hi
  obtain ⟨b,hb,eb⟩ := representativeForBand edge j hj
  obtain ⟨c,hc,ec⟩ := representativeForBand edge h hh
  have ca := representative_bound ha
  have cb := representative_bound hb
  have cc := representative_bound hc
  have t' := turn_model_transport po pi hi hj hh ca cb cc ea eb ec t
  have d₁ : c ≠ a := by
    intro e
    exact hn₁ (ec.symm.trans ((congrArg (tag edge) e).trans ea))
  have d₂ : c ≠ b := by
    intro e
    exact hn₂ (ec.symm.trans ((congrArg (tag edge) e).trans eb))
  have no := checker_cannot_span31 l rgs ha hb hc d₁ d₂
    (baseSlotPass_sound po pi) (turnSlotPass_sound po pi ca cb cc t')
  simpa only [ea,eb,ec] using no

theorem abstract_positive32 :
    PortModel 3 0 identityEdges id (fun _ => 0) ∧
      PortModel 4 1 identityEdges id (fun _ => 0) ∧
      TurnModel id (fun _ => 0) (fun _ => 0) 1 2 3 3 2 ∧
      InRationalSpan identityEdges 1 2 3 := by
  have po : ∀ a b : Fin 8,
      tag identityEdges a.val = tag identityEdges b.val ↔
        bandLine 0 a.val = bandLine 0 b.val ∧
        Int.ModEq 3 (slotValue 0 (fun _ => 0) a.val) (slotValue 0 (fun _ => 0) b.val) := by decide +kernel
  have pi : ∀ a b : Fin 8,
      tag identityEdges a.val = tag identityEdges b.val ↔
        bandLine 1 a.val = bandLine 1 b.val ∧
        Int.ModEq 4 (slotValue 1 (fun _ => 0) a.val) (slotValue 1 (fun _ => 0) b.val) := by decide +kernel
  refine ⟨fun a ha b hb => po ⟨a,ha⟩ ⟨b,hb⟩,fun a ha b hb => pi ⟨a,ha⟩ ⟨b,hb⟩,?_,positive32_span⟩
  unfold TurnModel
  decide +kernel

open Lean in
run_cmd do
  for n in [``representativeForBand,``abstractSlots_no_span31,``abstract_positive32] do
    let used ← Lean.collectAxioms n
    unless used.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartSlots
