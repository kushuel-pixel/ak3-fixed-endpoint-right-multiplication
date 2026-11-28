import AK3YBoundaryGroup

namespace AK3.YBoundary
open AK3.Class31Orbit (fQuot fPi fx fy)
open AK3.LeadingN (leadingMiddle height height_power height_conj)
open AK3.YSeam (relativeFirst target_power_spelling)
open AK3.WeightedExit.BrittonSpelling (eval)
open AK3.RestartExit (rowsGroup row1_mem row2_mem basisRun lastBlock basis_closure
  before_last_pullback xY xy_ne_one project project_basis_run project_block D3 ExcludesEndpoints
  image_E3 image_D3 degree)
open AK3.WeightedExit (r)
open AK3.Class31Route (S E3 groupRun_append)
open AK3.RawCN (NOnly COnly conjOf basisOf cn_eval rawLeadingMiddle raw_leading_eval word_exclusion)
open Verify.AtomicSemantics (Move groupRun wordRun evalState)
noncomputable section

theorem no_target_in_K (δ : Relative) (hd : δ.Good) (k e : ℤ) (he : e≠0) (w : fQuot) :
    w*(xY k)^e*w⁻¹∉K δ := by
  intro hw
  let u := w*(xY k)^e*w⁻¹
  have hu : height degree u=e := by
    unfold u
    rw [height_conj,height_power degree _ (AK3.RawCN.xy_height k)]
  have ne : u≠1 := by
    intro h
    rw [h] at hu
    unfold height at hu
    rw [degree.map_one] at hu
    exact he hu.symm
  obtain ⟨s,a,hs,ha,_,lower,upper⟩ := subgroup_element_long δ hd u hw ne
  obtain ⟨t,b,ht,hb,sz⟩ := target_power_spelling k e
  have hc : eval s=(a⁻¹*w*b)*eval t*(a⁻¹*w*b)⁻¹ := by
    calc
      _ = a⁻¹*(a*eval s*a⁻¹)*a := by group
      _ = _ := by rw [←ha]; unfold u; rw [hb]; group
  have lens := AK3.WeightedExit.HNNBinding.cyclic_length_invariant s t hs ht ⟨_,hc⟩
  rw [hu,lens,sz] at lower upper
  cases e <;> simp at lower upper he <;> omega


private theorem pair_le {p : fQuot×fQuot} {J : Subgroup fQuot} (h1 : p.1∈J) (h2 : p.2∈J) :
    rowsGroup p≤J := by
  apply (Subgroup.closure_le _).2
  intro x hx
  rcases (show x=p.1 ∨ x=p.2 by
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hx) with rfl|rfl
  · exact h1
  · exact h2

private theorem conj_pow (c w : fQuot) (e : ℤ) :
    c*w^e*c⁻¹=(c*w*c⁻¹)^e := map_zpow (MulAut.conj c).toMonoidHom w e

private theorem middle_in (δ : Relative) (a b : fQuot) (h : a⁻¹*b=δ.value) (n₀ n₁ : List AK3.RestartHistory.Move) :
    rowsGroup (leadingMiddle r a b n₀ n₁)≤(K δ).comap (MulAut.conj a⁻¹).toMonoidHom := by
  let p := basisRun n₀ ((1:fQuot),r)
  have sub : rowsGroup p≤Subgroup.closure {r} := by
    unfold p
    rw [basis_closure]
    exact pair_le (Subgroup.closure ({r}:Set fQuot)).one_mem (Subgroup.mem_closure_singleton_self r)
  obtain ⟨i,hi⟩ := Subgroup.mem_closure_singleton.mp (sub (row1_mem p))
  obtain ⟨l,hl⟩ := Subgroup.mem_closure_singleton.mp (sub (row2_mem p))
  have b' : b=a*δ.value := by rw [←h,mul_inv_cancel_left]
  unfold leadingMiddle
  rw [basis_closure]
  apply pair_le
  · change a⁻¹*(a*p.1*a⁻¹)*(a⁻¹)⁻¹∈K δ
    have e : a⁻¹*(a*p.1*a⁻¹)*(a⁻¹)⁻¹=p.1 := by group
    rw [e,←hi]
    exact (K δ).zpow_mem (Subgroup.subset_closure (Set.mem_insert _ _)) _
  · change a⁻¹*(b*p.2*b⁻¹)*(a⁻¹)⁻¹∈K δ
    have e : a⁻¹*(b*p.2*b⁻¹)*(a⁻¹)⁻¹=δ.value*p.2*(δ.value)⁻¹ := by rw [b']; group
    rw [e,←hl,conj_pow]
    change (shifted δ)^l∈K δ
    exact (K δ).zpow_mem (Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))) _

/-- All Nielsen lists and both blocks are otherwise arbitrary. The only
quotient restriction is on the relative first conjugator, not on a row
height, cyclicity, or survival. -/
theorem leading_relative_exclusion (δ : Relative) (hd : δ.Good) (k : ℤ) (a b c d : fQuot)
    (rel : a⁻¹*b=δ.value) (n₀ n₁ n₂ : List AK3.RestartHistory.Move) :
    basisRun n₂ (lastBlock (leadingMiddle r a b n₀ n₁) c d)≠(1,xY k) := by
  intro hit
  let p := leadingMiddle r a b n₀ n₁
  have inside := middle_in δ a b rel n₀ n₁
  have ruled (u v : fQuot) (e : ℤ) (he : e≠0) (h : u=v⁻¹*(xY k)^e*v)
      (hm : u∈rowsGroup p) : False := by
    have aMem := inside hm
    change a⁻¹*u*(a⁻¹)⁻¹∈K δ at aMem
    rw [h] at aMem
    have same : a⁻¹*(v⁻¹*(xY k)^e*v)*(a⁻¹)⁻¹ =
        (a⁻¹*v⁻¹)*(xY k)^e*(a⁻¹*v⁻¹)⁻¹ := by group
    rw [same] at aMem
    exact no_target_in_K δ hd k e he _ aMem
  obtain ⟨e,he,h⟩|⟨e,he,h⟩ := before_last_pullback p c d (xY k) (xy_ne_one k) n₂ hit
  · exact ruled p.1 c e he h (row1_mem p)
  · exact ruled p.2 d e he h (row2_mem p)

theorem raw_relative_two_xy (δ : Relative) (hd : δ.Good) (k : ℤ) (n₀ c₁ n₁ c₂ n₂ : List Move)
    (h₀ : NOnly n₀) (hc₁ : COnly c₁) (h₁ : NOnly n₁) (hc₂ : COnly c₂) (h₂ : NOnly n₂)
    (rel : relativeFirst c₁=δ.value) :
    project (groupRun ((n₀++(c₁++n₁))++(c₂++n₂)) (evalState S))≠(1,xY k) := by
  rw [groupRun_append,cn_eval c₂ n₂ hc₂ h₂,project_basis_run,project_block]
  change basisRun (basisOf n₂)
    (lastBlock (project (rawLeadingMiddle n₀ c₁ n₁))
      (fPi (conjOf c₂).1) (fPi (conjOf c₂).2))≠(1,xY k)
  rw [raw_leading_eval n₀ c₁ n₁ h₀ hc₁ h₁]
  exact leading_relative_exclusion δ hd k _ _ _ _ rel _ _ _

theorem raw_relative_two_words (δ : Relative) (hd : δ.Good) (n₀ c₁ n₁ c₂ n₂ : List Move)
    (h₀ : NOnly n₀) (hc₁ : COnly c₁) (h₁ : NOnly n₁) (hc₂ : COnly c₂) (h₂ : NOnly n₂)
    (rel : relativeFirst c₁=δ.value) :
    wordRun ((n₀++(c₁++n₁))++(c₂++n₂)) S≠E3 ∧
    wordRun ((n₀++(c₁++n₁))++(c₂++n₂)) S≠D3 := by
  apply word_exclusion
  unfold ExcludesEndpoints
  rw [image_E3,image_D3]
  exact ⟨raw_relative_two_xy δ hd 1 n₀ c₁ n₁ c₂ n₂ h₀ hc₁ h₁ hc₂ h₂ rel,
    raw_relative_two_xy δ hd (-3) n₀ c₁ n₁ c₂ n₂ h₀ hc₁ h₁ hc₂ h₂ rel⟩

def yyx : Relative := ⟨true,true,.one true,2,0⟩
def Xyx : Relative := ⟨false,true,.more 1 (.one true),0,0⟩
theorem boundary_positive_controls :
    yyx.Good ∧ yyx.value=fy^(2:ℤ)*fx ∧ Xyx.Good ∧ Xyx.value=fx⁻¹*fy*fx := by
  simp [yyx,Xyx,Relative.Good,Relative.value,Run.spell,Run.core,Run.Good,Run.stable,
    leftOK,rightOK,follows,AK3.WeightedExit.BrittonSpelling.allowed]


end
open Lean in
run_cmd do
  for d in [``no_target_in_K,``boundary_positive_controls,``leading_relative_exclusion,``raw_relative_two_xy,``raw_relative_two_words] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.YBoundary
