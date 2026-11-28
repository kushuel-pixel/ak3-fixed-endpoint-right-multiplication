import AK3TerminalEuclid
import AK3LeadingNCore

namespace AK3.Terminal
open AK3.RestartExit (rowsGroup row1_mem row2_mem basisRun basis_closure lastBlock)
open AK3.RawCN (NOnly basisOf)
open AK3.LeadingN (height height_power height_conj)
open Verify.AtomicSemantics (Move)
noncomputable section

variable {G : Type*} [Group G]

def CanEnd (p : G×G) (z : G) : Prop :=
  ∃ c d : G, ∃ ns : List Move, NOnly ns ∧ basisRun (basisOf ns) (lastBlock p c d)=(1,z)

def RowGood (χ : G →* Multiplicative ℤ) (z w : G) : Prop :=
  ∃ c : G, w=c*z^(height χ w)*c⁻¹

def CoprimeRows (χ : G →* Multiplicative ℤ) (p : G×G) : Prop :=
  (height χ p.1).natAbs.gcd (height χ p.2).natAbs=1

private theorem rows_le {p : G×G} {K : Subgroup G} (hl : p.1∈K) (hr : p.2∈K) : rowsGroup p≤K := by
  apply (Subgroup.closure_le _).2
  intro g hg
  rcases (show g=p.1 ∨ g=p.2 by
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hg) with rfl|rfl
  · exact hl
  · exact hr

private theorem endpoint_rows (z : G) : rowsGroup ((1:G),z)=Subgroup.closure ({z}:Set G) := by
  apply le_antisymm (rows_le (Subgroup.closure ({z}:Set G)).one_mem (Subgroup.mem_closure_singleton_self z))
  exact (Subgroup.closure_le _).2 (Set.singleton_subset_iff.mpr (row2_mem (1,z)))

private def heightDivisor (χ : G →* Multiplicative ℤ) (d : ℤ) : Subgroup G where
  carrier := {g | d∣height χ g}
  one_mem' := by simp [height]
  mul_mem' := by
    intro a b ha hb
    change d∣height χ a at ha
    change d∣height χ b at hb
    change d∣height χ (a*b)
    have e : height χ (a*b)=height χ a+height χ b :=
      congrArg Multiplicative.toAdd (χ.map_mul a b)
    rw [e]
    exact dvd_add ha hb
  inv_mem' := by
    intro a ha
    change d∣height χ a at ha
    change d∣height χ a⁻¹
    have e : height χ a⁻¹= -height χ a :=
      congrArg Multiplicative.toAdd (χ.map_inv a)
    rw [e]
    exact dvd_neg.mpr ha

/-- Both rows, not merely one, are conjugate to their correctly signed
powers. Coprimality follows from preservation of the generated subgroup. -/
theorem necessary (χ : G →* Multiplicative ℤ) (p : G×G) (z : G)
    (hz : height χ z=1) (h : CanEnd p z) :
    CoprimeRows χ p ∧ RowGood χ z p.1 ∧ RowGood χ z p.2 := by
  obtain ⟨c,d,ns,_,hit⟩ := h
  let q := lastBlock p c d
  have span : rowsGroup q=Subgroup.closure {z} := by
    rw [←basis_closure (basisOf ns) q,hit,endpoint_rows]
  have q1 : q.1∈Subgroup.closure {z} := span ▸ row1_mem q
  have q2 : q.2∈Subgroup.closure {z} := span ▸ row2_mem q
  obtain ⟨a,ha⟩ := Subgroup.mem_closure_singleton.mp q1
  obtain ⟨b,hb⟩ := Subgroup.mem_closure_singleton.mp q2
  have l : height χ q.1=height χ p.1 := height_conj χ _ _
  have r : height χ q.2=height χ p.2 := height_conj χ _ _
  have al : a=height χ p.1 := by rw [←l,←ha,height_power χ _ hz]
  have br : b=height χ p.2 := by rw [←r,←hb,height_power χ _ hz]
  refine ⟨?_,⟨c⁻¹,?_⟩,⟨d⁻¹,?_⟩⟩
  · let g := (height χ p.1).natAbs.gcd (height χ p.2).natAbs
    have hl : q.1∈heightDivisor χ g := by
      change (g:ℤ)∣height χ q.1
      rw [l,Int.natCast_dvd]
      exact Nat.gcd_dvd_left _ _
    have hr : q.2∈heightDivisor χ g := by
      change (g:ℤ)∣height χ q.2
      rw [r,Int.natCast_dvd]
      exact Nat.gcd_dvd_right _ _
    have sub := rows_le hl hr
    have mz : z∈rowsGroup q := span.symm ▸ Subgroup.mem_closure_singleton_self z
    have div : (g:ℤ)∣height χ z := sub mz
    rw [hz,Int.natCast_dvd] at div
    change g=1
    exact Nat.dvd_one.mp div
  · rw [←al,ha]
    change p.1=c⁻¹*(c*p.1*c⁻¹)*(c⁻¹)⁻¹
    group
  · rw [←br,hb]
    change p.2=d⁻¹*(d*p.2*d⁻¹)*(d⁻¹)⁻¹
    group

theorem sufficient (χ : G →* Multiplicative ℤ) (p : G×G) (z : G)
    (hg : CoprimeRows χ p) (h₁ : RowGood χ z p.1) (h₂ : RowGood χ z p.2) :
    CanEnd p z := by
  obtain ⟨c,hc⟩ := h₁
  obtain ⟨d,hd⟩ := h₂
  obtain ⟨ns,hn,he⟩ := signed_trace z (height χ p.1) (height χ p.2) hg
  refine ⟨c⁻¹,d⁻¹,ns,hn,?_⟩
  have e : lastBlock p c⁻¹ d⁻¹=(z^(height χ p.1),z^(height χ p.2)) := by
    apply Prod.ext
    · change c⁻¹*p.1*(c⁻¹)⁻¹=_
      conv_lhs => rw [hc]
      group
    · change d⁻¹*p.2*(d⁻¹)⁻¹=_
      conv_lhs => rw [hd]
      group
  rw [e]
  exact he

theorem exact_criterion (χ : G →* Multiplicative ℤ) (p : G×G) (z : G)
    (hz : height χ z=1) :
    CanEnd p z ↔ CoprimeRows χ p ∧ RowGood χ z p.1 ∧ RowGood χ z p.2 :=
  ⟨necessary χ p z hz,fun h => sufficient χ p z h.1 h.2.1 h.2.2⟩

end
open Lean in
run_cmd do
  for d in [``necessary,``sufficient,``exact_criterion] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"

end AK3.Terminal
