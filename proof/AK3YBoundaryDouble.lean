import AK3YBoundaryRoutes

namespace AK3.YBoundary
open AK3.Class31Orbit (fQuot fPi fx fy)
open AK3.LeadingN (leadingMiddle height)
open AK3.YCycle (leadingMiddle_change_powers)
open AK3.RestartExit (rowsGroup row1_mem row2_mem basisRun lastBlock basis_closure xY project
  project_basis_run project_block D3 ExcludesEndpoints image_E3 image_D3 degree)
open AK3.WeightedExit (r)
open AK3.Class31Route (S E3 groupRun_append)
open AK3.RawCN (NOnly COnly conjOf basisOf cn_eval rawLeadingMiddle raw_leading_eval word_exclusion)
open AK3.YSeam (relativeFirst)
open Verify.AtomicSemantics (Move groupRun wordRun evalState)
noncomputable section

theorem leading_double_relative (δ : Relative) (hd : δ.Good) (i t k : ℤ) (a b c d : fQuot)
    (rel : a⁻¹*b=r^i*δ.value*r^t) (n₀ n₁ n₂ : List AK3.RestartHistory.Move) :
    basisRun n₂ (lastBlock (leadingMiddle r a b n₀ n₁) c d) ≠ (1,xY k) := by
  rw [←leadingMiddle_change_powers r a b i (-t) n₀ n₁]
  apply leading_relative_exclusion δ hd k _ _ _ _
  rw [mul_inv_rev,zpow_neg]
  calc
    _ = (r^i)⁻¹*(a⁻¹*b)*(r^t)⁻¹ := by group
    _ = _ := by rw [rel]; group

theorem raw_double_two_xy (δ : Relative) (hd : δ.Good) (i t k : ℤ) (n₀ c₁ n₁ c₂ n₂ : List Move)
    (h₀ : NOnly n₀) (hc₁ : COnly c₁) (h₁ : NOnly n₁) (hc₂ : COnly c₂) (h₂ : NOnly n₂)
    (rel : relativeFirst c₁=r^i*δ.value*r^t) :
    project (groupRun ((n₀++(c₁++n₁))++(c₂++n₂)) (evalState S))≠(1,xY k) := by
  rw [groupRun_append,cn_eval c₂ n₂ hc₂ h₂,project_basis_run,project_block]
  change basisRun (basisOf n₂)
    (lastBlock (project (rawLeadingMiddle n₀ c₁ n₁))
      (fPi (conjOf c₂).1) (fPi (conjOf c₂).2))≠(1,xY k)
  rw [raw_leading_eval n₀ c₁ n₁ h₀ hc₁ h₁]
  exact leading_double_relative δ hd i t k _ _ _ _ rel _ _ _

theorem raw_double_two_words (δ : Relative) (hd : δ.Good) (i t : ℤ) (n₀ c₁ n₁ c₂ n₂ : List Move)
    (h₀ : NOnly n₀) (hc₁ : COnly c₁) (h₁ : NOnly n₁) (hc₂ : COnly c₂) (h₂ : NOnly n₂)
    (rel : relativeFirst c₁=r^i*δ.value*r^t) :
    wordRun ((n₀++(c₁++n₁))++(c₂++n₂)) S≠E3 ∧
    wordRun ((n₀++(c₁++n₁))++(c₂++n₂)) S≠D3 := by
  apply word_exclusion
  unfold ExcludesEndpoints
  rw [image_E3,image_D3]
  exact ⟨raw_double_two_xy δ hd i t 1 n₀ c₁ n₁ c₂ n₂ h₀ hc₁ h₁ hc₂ h₂ rel,
    raw_double_two_xy δ hd i t (-3) n₀ c₁ n₁ c₂ n₂ h₀ hc₁ h₁ hc₂ h₂ rel⟩

theorem non_y_power_control (l : ℤ) : r*Xyx.value*r≠fy^l := by
  intro eq
  have hr : height degree r=1 := AK3.RawCN.r_height
  have hd : height degree Xyx.value=0 := by
    rw [boundary_positive_controls.2.2.2]
    decide +kernel
  have hy : height degree (fy^l)=0 := by
    unfold height
    rw [degree.map_zpow,show degree fy=1 from rfl,one_zpow]
    rfl
  have mul (g h : fQuot) : height degree (g*h)=height degree g+height degree h :=
    congrArg Multiplicative.toAdd (degree.map_mul g h)
  have h := congrArg (height degree) eq
  rw [mul,mul,hr,hd,hy] at h
  omega

end
open Lean in
run_cmd do
  for d in [``leading_double_relative,``raw_double_two_xy,
    ``raw_double_two_words,``non_y_power_control] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"

end AK3.YBoundary
