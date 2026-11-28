import AK3LeadingNSurvivor

namespace AK3.RawCN
open AK3.Class31Orbit (fPi fy)
open AK3.LeadingN (height leadingMiddle InOneCyclic)
open AK3.RestartExit (project degree xY basisRun basisStep lastBlock
  ExcludesEndpoints D3 project_basis_run project_block image_E3 image_D3
  row1_mem row2_mem)
open AK3.Class31Route (S E3 groupRun_append)
open Verify.AtomicSemantics (Move moveId groupRun wordRun evalState GroupState)
open AK3.WeightedExit (r rShift HasSurvivingRow)
noncomputable section

theorem raw_leading_survivor_xy (n₀ c₁ n₁ c₂ n₂ : List Move)
    (h₀ : NOnly n₀) (hc₁ : COnly c₁) (h₁ : NOnly n₁) (hc₂ : COnly c₂) (h₂ : NOnly n₂)
    (hg : HasSurvivingRow (project (rawLeadingMiddle n₀ c₁ []))
      (project (rawLeadingMiddle n₀ c₁ n₁))) (k : ℤ) :
    project (groupRun ((n₀++(c₁++n₁))++(c₂++n₂)) (evalState S))≠(1,xY k) := by
  have nil : NOnly ([] : List Move) := by simp [NOnly]
  rw [raw_leading_eval n₀ c₁ [] h₀ hc₁ nil,
      raw_leading_eval n₀ c₁ n₁ h₀ hc₁ h₁] at hg
  rw [groupRun_append,cn_eval c₂ n₂ hc₂ h₂,project_basis_run,project_block]
  change basisRun (basisOf n₂)
    (lastBlock (project (rawLeadingMiddle n₀ c₁ n₁))
      (fPi (conjOf c₂).1) (fPi (conjOf c₂).2))≠(1,xY k)
  rw [raw_leading_eval n₀ c₁ n₁ h₀ hc₁ h₁]
  exact AK3.LeadingN.leading_two_survivor _ _ _ _ _ _ _ k hg

theorem raw_leading_survivor_words (n₀ c₁ n₁ c₂ n₂ : List Move)
    (h₀ : NOnly n₀) (hc₁ : COnly c₁) (h₁ : NOnly n₁) (hc₂ : COnly c₂) (h₂ : NOnly n₂)
    (hg : HasSurvivingRow (project (rawLeadingMiddle n₀ c₁ []))
      (project (rawLeadingMiddle n₀ c₁ n₁))) :
    wordRun ((n₀++(c₁++n₁))++(c₂++n₂)) S≠E3 ∧ wordRun ((n₀++(c₁++n₁))++(c₂++n₂)) S≠D3 := by
  apply word_exclusion
  unfold ExcludesEndpoints
  rw [image_E3,image_D3]
  exact ⟨raw_leading_survivor_xy n₀ c₁ n₁ c₂ n₂ h₀ hc₁ h₁ hc₂ h₂ hg 1,
    raw_leading_survivor_xy n₀ c₁ n₁ c₂ n₂ h₀ hc₁ h₁ hc₂ h₂ hg (-3)⟩

private theorem survivor_typed : NOnly [.m2] ∧ COnly [.m12] ∧ NOnly [.m4] := by
  simp [NOnly,COnly,moveId]

theorem survivor_control_rows :
    project (rawLeadingMiddle [.m2] [.m12] []) = (r,rShift 1) ∧
    project (rawLeadingMiddle [.m2] [.m12] [.m4]) = (r,rShift 1*r) := by
  have nil : NOnly ([] : List Move) := by simp [NOnly]
  rw [raw_leading_eval _ _ _ survivor_typed.1 survivor_typed.2.1 nil,
      raw_leading_eval _ _ _ survivor_typed.1 survivor_typed.2.1 survivor_typed.2.2]
  have hx : fPi Verify.y=fy := rfl
  simp [leadingMiddle,basisOf,toBasis,basisRun,basisStep,conjOf,accum,conjugator,lastBlock,hx,rShift]

theorem survivor_control_hyp :
    HasSurvivingRow (project (rawLeadingMiddle [.m2] [.m12] []))
      (project (rawLeadingMiddle [.m2] [.m12] [.m4])) := by
  rw [survivor_control_rows.1,survivor_control_rows.2]
  refine Or.inl ⟨?_,Or.inl ⟨1,Or.inl ?_⟩⟩
  · intro e
    change r=1 at e
    have h := r_height
    unfold height at h
    rw [e,degree.map_one] at h
    exact (by decide : (1:Multiplicative ℤ).toAdd≠1) h
  · simp

theorem survivor_control_not_cyclic :
    ¬ InOneCyclic (project (rawLeadingMiddle [.m2] [.m12] [.m4])) := by
  let p := project (rawLeadingMiddle [.m2] [.m12] [.m4])
  intro h
  obtain ⟨g,h⟩ := h
  obtain ⟨i,hi⟩ := Subgroup.mem_closure_singleton.mp (h (row1_mem p))
  obtain ⟨j,hj⟩ := Subgroup.mem_closure_singleton.mp (h (row2_mem p))
  have eq : p.1*p.2=p.2*p.1 := by rw [←hi,←hj,←zpow_add,←zpow_add,add_comm i j]
  dsimp only [p] at eq
  rw [survivor_control_rows.2] at eq
  have h7 := congrArg AK3.WeightedExit.Dihedral.image eq
  simp only [MonoidHom.map_mul,AK3.WeightedExit.Dihedral.image_r,
    AK3.WeightedExit.Dihedral.image_shift_r] at h7
  have bad := congrArg (fun a : AK3.WeightedExit.Dihedral.Act7 => MulOpposite.unop a 0) h7
  exact (by decide +kernel : (5:ZMod 7)≠1) bad

theorem survivor_control_nonzero :
    let p := project (rawLeadingMiddle [.m2] [.m12] [.m4])
    height degree p.1=1 ∧ height degree p.2=2 := by
  dsimp only
  rw [survivor_control_rows.2]
  have h : height degree (rShift 1)=1 := (AK3.LeadingN.height_conj degree _ _).trans r_height
  refine ⟨r_height,?_⟩
  have e : degree r=Multiplicative.ofAdd 1 := Multiplicative.toAdd.injective r_height
  have ee : degree (rShift 1)=Multiplicative.ofAdd 1 := Multiplicative.toAdd.injective h
  unfold height
  rw [degree.map_mul,ee,e]
  decide +kernel

theorem survivor_control_excludes (c n : List Move) (hc : COnly c) (hn : NOnly n) :
    wordRun (([.m2]++([.m12]++[.m4]))++(c++n)) S≠E3 ∧
    wordRun (([.m2]++([.m12]++[.m4]))++(c++n)) S≠D3 :=
  raw_leading_survivor_words _ _ _ _ _ survivor_typed.1 survivor_typed.2.1 survivor_typed.2.2 hc hn
    survivor_control_hyp

end
open Lean in
run_cmd do
  for d in [``raw_leading_survivor_xy,``raw_leading_survivor_words,``survivor_control_rows,
      ``survivor_control_hyp,``survivor_control_not_cyclic,``survivor_control_nonzero,
      ``survivor_control_excludes] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RawCN
