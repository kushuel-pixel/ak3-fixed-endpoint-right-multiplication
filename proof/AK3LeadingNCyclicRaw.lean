import AK3LeadingNCyclicCore

namespace AK3.RawCN
open AK3.Class31Orbit (fPi fy)
open AK3.LeadingN (height leadingMiddle InOneCyclic cyclic_of_powers)
open AK3.RestartExit (project degree xY basisRun basisStep lastBlock
  ExcludesEndpoints D3 project_basis_run project_block image_E3 image_D3)
open AK3.Class31Route (S E3 groupRun_append)
open Verify.AtomicSemantics (Move moveId groupRun wordRun evalState GroupState)
open AK3.WeightedExit (r rShift)
noncomputable section

theorem raw_leading_cyclic_xy (n₀ c₁ n₁ c₂ n₂ : List Move)
    (h₀ : NOnly n₀) (hc₁ : COnly c₁) (h₁ : NOnly n₁) (hc₂ : COnly c₂) (h₂ : NOnly n₂)
    (hg : InOneCyclic (project (rawLeadingMiddle n₀ c₁ n₁))) (k : ℤ) :
    project (groupRun ((n₀++(c₁++n₁))++(c₂++n₂)) (evalState S))≠(1,xY k) := by
  rw [raw_leading_eval n₀ c₁ n₁ h₀ hc₁ h₁] at hg
  rw [groupRun_append,cn_eval c₂ n₂ hc₂ h₂,project_basis_run,project_block]
  change basisRun (basisOf n₂)
    (lastBlock (project (rawLeadingMiddle n₀ c₁ n₁))
      (fPi (conjOf c₂).1) (fPi (conjOf c₂).2))≠(1,xY k)
  rw [raw_leading_eval n₀ c₁ n₁ h₀ hc₁ h₁]
  exact AK3.LeadingN.leading_two_cyclic degree r (xY k) r_height (xy_height k)
    (AK3.WeightedExit.HNNBinding.r_power_not_conj_xy k) _ _ _ _ _ _ _ hg

theorem raw_leading_cyclic_words (n₀ c₁ n₁ c₂ n₂ : List Move)
    (h₀ : NOnly n₀) (hc₁ : COnly c₁) (h₁ : NOnly n₁) (hc₂ : COnly c₂) (h₂ : NOnly n₂)
    (hg : InOneCyclic (project (rawLeadingMiddle n₀ c₁ n₁))) :
    wordRun ((n₀++(c₁++n₁))++(c₂++n₂)) S≠E3 ∧ wordRun ((n₀++(c₁++n₁))++(c₂++n₂)) S≠D3 := by
  apply word_exclusion
  unfold ExcludesEndpoints
  rw [image_E3,image_D3]
  exact ⟨raw_leading_cyclic_xy n₀ c₁ n₁ c₂ n₂ h₀ hc₁ h₁ hc₂ h₂ hg 1,
    raw_leading_cyclic_xy n₀ c₁ n₁ c₂ n₂ h₀ hc₁ h₁ hc₂ h₂ hg (-3)⟩

private theorem typed_control : NOnly [.m2] ∧ COnly [.m8,.m12] ∧ NOnly [.m4] := by
  simp [NOnly,COnly,moveId]

def cyclicControl : GroupState := rawLeadingMiddle [.m2] [.m8,.m12] [.m4]

theorem cyclic_control_rows : project cyclicControl=(rShift 1,(rShift 1)^(2:ℤ)) := by
  unfold cyclicControl
  rw [raw_leading_eval _ _ _ typed_control.1 typed_control.2.1 typed_control.2.2]
  have hx : fPi Verify.y=fy := rfl
  simp [leadingMiddle,basisOf,toBasis,basisRun,basisStep,conjOf,accum,conjugator,lastBlock,
    hx,rShift,zpow_ofNat,pow_two]

theorem cyclic_control_nonzero :
    height degree (project cyclicControl).1=1 ∧
    height degree (project cyclicControl).2=2 ∧ InOneCyclic (project cyclicControl) := by
  rw [cyclic_control_rows]
  have h : height degree (rShift 1)=1 :=
    (AK3.LeadingN.height_conj degree _ _).trans r_height
  exact ⟨h, AK3.LeadingN.height_power degree _ h 2, cyclic_of_powers (rShift 1) 1 2 (zpow_one _).symm rfl⟩

theorem cyclic_control_excludes (c n : List Move) (hc : COnly c) (hn : NOnly n) :
    wordRun (([.m2]++([.m8,.m12]++[.m4]))++(c++n)) S≠E3 ∧
    wordRun (([.m2]++([.m8,.m12]++[.m4]))++(c++n)) S≠D3 :=
  raw_leading_cyclic_words _ _ _ _ _ typed_control.1 typed_control.2.1 typed_control.2.2 hc hn
    cyclic_control_nonzero.2.2

end
open Lean in
run_cmd do
  for d in [``raw_leading_cyclic_xy,``raw_leading_cyclic_words,``cyclic_control_rows,
      ``cyclic_control_nonzero,``cyclic_control_excludes] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RawCN
