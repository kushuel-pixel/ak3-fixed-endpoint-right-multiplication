import AK3LeadingNCore
import AK3RawCNRoutes

namespace AK3.RawCN
open AK3.Class31Orbit (fPi)
open AK3.LeadingN (height leadingMiddle)
open AK3.RestartExit (project degree degree_word degree_xy xY basisRun basisStep lastBlock
  ExcludesEndpoints D3 project_basis_run project_block image_E3 image_D3)
open AK3.Class31Route (S E3 groupRun_append)
open Verify.AtomicSemantics (Move moveId groupRun wordRun evalState GroupState)
open AK3.WeightedExit (r rShift start_left_trivial)
noncomputable section

theorem r_height : height degree r=1 := by
  change (degree (fPi (evalState S).2)).toAdd=1
  rw [degree_word]
  decide +kernel

theorem xy_height (k : ℤ) : height degree (xY k)=1 := by
  unfold height
  rw [degree_xy]
  rfl

def rawLeadingMiddle (n₀ c₁ n₁ : List Move) : GroupState :=
  groupRun (n₀++(c₁++n₁)) (evalState S)

theorem raw_leading_eval (n₀ c₁ n₁ : List Move) (h₀ : NOnly n₀)
    (hc : COnly c₁) (h₁ : NOnly n₁) :
    project (rawLeadingMiddle n₀ c₁ n₁) =
      leadingMiddle r (fPi (conjOf c₁).1) (fPi (conjOf c₁).2) (basisOf n₀) (basisOf n₁) := by
  unfold rawLeadingMiddle
  rw [groupRun_append,n_run n₀ h₀,cn_eval c₁ n₁ hc h₁,
      project_basis_run,project_block,project_basis_run]
  have h : project (evalState S)=(1,r) := Prod.ext start_left_trivial rfl
  rw [h]
  rfl

def hasZeroHeight (p : GroupState) : Prop :=
  height degree (project p).1=0 ∨ height degree (project p).2=0

theorem raw_leading_two_xy (n₀ c₁ n₁ c₂ n₂ : List Move)
    (h₀ : NOnly n₀) (hc₁ : COnly c₁) (h₁ : NOnly n₁) (hc₂ : COnly c₂) (h₂ : NOnly n₂)
    (hz : hasZeroHeight (rawLeadingMiddle n₀ c₁ n₁)) (k : ℤ) :
    project (groupRun ((n₀++(c₁++n₁))++(c₂++n₂)) (evalState S))≠(1,xY k) := by
  unfold hasZeroHeight at hz
  rw [raw_leading_eval n₀ c₁ n₁ h₀ hc₁ h₁] at hz
  rw [groupRun_append,cn_eval c₂ n₂ hc₂ h₂,project_basis_run,project_block]
  change basisRun (basisOf n₂)
    (lastBlock (project (rawLeadingMiddle n₀ c₁ n₁))
      (fPi (conjOf c₂).1) (fPi (conjOf c₂).2))≠(1,xY k)
  rw [raw_leading_eval n₀ c₁ n₁ h₀ hc₁ h₁]
  exact AK3.LeadingN.leading_two_exclusion degree r (xY k) r_height (xy_height k)
    (AK3.WeightedExit.HNNBinding.r_power_not_conj_xy k) _ _ _ _ _ _ _ hz

theorem raw_leading_two_endpoints (n₀ c₁ n₁ c₂ n₂ : List Move)
    (h₀ : NOnly n₀) (hc₁ : COnly c₁) (h₁ : NOnly n₁) (hc₂ : COnly c₂) (h₂ : NOnly n₂)
    (hz : hasZeroHeight (rawLeadingMiddle n₀ c₁ n₁)) :
    ExcludesEndpoints (project (groupRun ((n₀++(c₁++n₁))++(c₂++n₂)) (evalState S))) := by
  unfold ExcludesEndpoints
  rw [image_E3,image_D3]
  exact ⟨raw_leading_two_xy n₀ c₁ n₁ c₂ n₂ h₀ hc₁ h₁ hc₂ h₂ hz 1,
    raw_leading_two_xy n₀ c₁ n₁ c₂ n₂ h₀ hc₁ h₁ hc₂ h₂ hz (-3)⟩

theorem raw_leading_two_words (n₀ c₁ n₁ c₂ n₂ : List Move)
    (h₀ : NOnly n₀) (hc₁ : COnly c₁) (h₁ : NOnly n₁) (hc₂ : COnly c₂) (h₂ : NOnly n₂)
    (hz : hasZeroHeight (rawLeadingMiddle n₀ c₁ n₁)) :
    wordRun ((n₀++(c₁++n₁))++(c₂++n₂)) S≠E3 ∧ wordRun ((n₀++(c₁++n₁))++(c₂++n₂)) S≠D3 :=
  word_exclusion _ (raw_leading_two_endpoints n₀ c₁ n₁ c₂ n₂ h₀ hc₁ h₁ hc₂ h₂ hz)

private theorem control_types : NOnly [.m2] ∧ COnly [.m12] ∧ NOnly [.m3,.m4,.m4] := by
  simp [NOnly,COnly,moveId]

/-- A genuine leading-N case: [2] applied before the first C, then
[12] and [3,4,4]. The central zero-degree row need not be trivial;
a hypothetical hit would have forced it to become trivial. -/
theorem exact_control_rows :
    (project (rawLeadingMiddle [.m2] [.m12] [.m3,.m4,.m4])).1=r*(rShift 1)⁻¹ := by
  rw [raw_leading_eval _ _ _ control_types.1 control_types.2.1 control_types.2.2]
  have hx : fPi Verify.y=AK3.Class31Orbit.fy := rfl
  simp [leadingMiddle,basisOf,toBasis,basisRun,basisStep,conjOf,accum,conjugator,lastBlock,
    hx,rShift]

theorem control_height_and_nontrivial :
    let p := project (rawLeadingMiddle [.m2] [.m12] [.m3,.m4,.m4])
    height degree p.1=0 ∧ p.1≠1 := by
  dsimp only
  rw [exact_control_rows]
  constructor
  · have e : degree r=Multiplicative.ofAdd 1 :=
      Multiplicative.toAdd.injective r_height
    have h : degree (rShift 1)=degree r :=
      Multiplicative.toAdd.injective (AK3.LeadingN.height_conj degree _ _)
    unfold height
    rw [degree.map_mul,degree.map_inv,h,mul_inv_cancel]
    rfl
  · intro e
    have hr : r=rShift 1 := mul_inv_eq_one.mp e
    have hh := congrArg AK3.WeightedExit.Dihedral.image hr
    rw [AK3.WeightedExit.Dihedral.image_r,AK3.WeightedExit.Dihedral.image_shift_r] at hh
    have q := congrArg
      (fun a : AK3.WeightedExit.Dihedral.Act7 => MulOpposite.unop a 0) hh
    exact (by decide +kernel : (3:ZMod 7)≠1) q

theorem exact_control_after (c n : List Move) (hc : COnly c) (hn : NOnly n) :
    wordRun (([.m2]++([.m12]++[.m3,.m4,.m4]))++(c++n)) S≠E3 ∧
    wordRun (([.m2]++([.m12]++[.m3,.m4,.m4]))++(c++n)) S≠D3 :=
  raw_leading_two_words _ _ _ _ _ control_types.1 control_types.2.1 control_types.2.2 hc hn
    (Or.inl control_height_and_nontrivial.1)

end
open Lean in
run_cmd do
  for d in [``r_height,``xy_height,``raw_leading_eval,``raw_leading_two_xy,
      ``raw_leading_two_endpoints,``raw_leading_two_words,``exact_control_rows,
      ``control_height_and_nontrivial,``exact_control_after] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RawCN
