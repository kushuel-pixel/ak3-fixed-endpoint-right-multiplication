import AK3YSeamTarget

namespace AK3.YSeam
open AK3.Class31Orbit (fQuot fPi fy)
open AK3.LeadingN (leadingMiddle)
open AK3.RestartExit (rowsGroup row1_mem row2_mem basisRun lastBlock basis_closure
  before_last_pullback xY xy_ne_one project project_basis_run project_block D3 ExcludesEndpoints
  image_E3 image_D3)
open AK3.WeightedExit (r rShift)
open AK3.Class31Route (S E3 groupRun_append)
open AK3.RawCN (NOnly COnly conjOf basisOf cn_eval rawLeadingMiddle raw_leading_eval word_exclusion)
open Verify.AtomicSemantics (Move groupRun wordRun evalState)
noncomputable section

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

private theorem middle_in (j : ℤ) (a b : fQuot) (h : a⁻¹*b=fy^j) (n₀ n₁ : List AK3.RestartHistory.Move) :
    rowsGroup (leadingMiddle r a b n₀ n₁)≤(K j).comap (MulAut.conj a⁻¹).toMonoidHom := by
  let p := basisRun n₀ ((1:fQuot),r)
  have sub : rowsGroup p≤Subgroup.closure {r} := by
    unfold p
    rw [basis_closure]
    exact pair_le (Subgroup.closure ({r}:Set fQuot)).one_mem (Subgroup.mem_closure_singleton_self r)
  obtain ⟨i,hi⟩ := Subgroup.mem_closure_singleton.mp (sub (row1_mem p))
  obtain ⟨l,hl⟩ := Subgroup.mem_closure_singleton.mp (sub (row2_mem p))
  have b' : b=a*fy^j := by rw [←h,mul_inv_cancel_left]
  unfold leadingMiddle
  rw [basis_closure]
  apply pair_le
  · change a⁻¹*(a*p.1*a⁻¹)*(a⁻¹)⁻¹∈K j
    have e : a⁻¹*(a*p.1*a⁻¹)*(a⁻¹)⁻¹=p.1 := by group
    rw [e,←hi]
    exact (K j).zpow_mem (Subgroup.subset_closure (Set.mem_insert _ _)) _
  · change a⁻¹*(b*p.2*b⁻¹)*(a⁻¹)⁻¹∈K j
    have e : a⁻¹*(b*p.2*b⁻¹)*(a⁻¹)⁻¹=fy^j*p.2*(fy^j)⁻¹ := by rw [b']; group
    rw [e,←hl,conj_pow]
    change (rShift j)^l∈K j
    exact (K j).zpow_mem (Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))) _

/-- All Nielsen lists and both blocks are otherwise arbitrary. The only
quotient restriction is on the relative first conjugator, not on a row
height, cyclicity, or survival. -/
theorem leading_relative_exclusion (j k : ℤ) (hj : j%3≠0) (a b c d : fQuot)
    (rel : a⁻¹*b=fy^j) (n₀ n₁ n₂ : List AK3.RestartHistory.Move) :
    basisRun n₂ (lastBlock (leadingMiddle r a b n₀ n₁) c d)≠(1,xY k) := by
  intro hit
  let p := leadingMiddle r a b n₀ n₁
  have inside := middle_in j a b rel n₀ n₁
  have ruled (u v : fQuot) (e : ℤ) (he : e≠0) (h : u=v⁻¹*(xY k)^e*v)
      (hm : u∈rowsGroup p) : False := by
    have aMem := inside hm
    change a⁻¹*u*(a⁻¹)⁻¹∈K j at aMem
    rw [h] at aMem
    have same : a⁻¹*(v⁻¹*(xY k)^e*v)*(a⁻¹)⁻¹ =
        (a⁻¹*v⁻¹)*(xY k)^e*(a⁻¹*v⁻¹)⁻¹ := by group
    rw [same] at aMem
    exact no_target_in_K j k e hj he _ aMem
  obtain ⟨e,he,h⟩|⟨e,he,h⟩ := before_last_pullback p c d (xY k) (xy_ne_one k) n₂ hit
  · exact ruled p.1 c e he h (row1_mem p)
  · exact ruled p.2 d e he h (row2_mem p)

def relativeFirst (c : List Move) : fQuot :=
    (fPi (conjOf c).1)⁻¹*fPi (conjOf c).2

theorem raw_relative_two_xy (j k : ℤ) (hj : j%3≠0) (n₀ c₁ n₁ c₂ n₂ : List Move)
    (h₀ : NOnly n₀) (hc₁ : COnly c₁) (h₁ : NOnly n₁) (hc₂ : COnly c₂) (h₂ : NOnly n₂)
    (rel : relativeFirst c₁=fy^j) :
    project (groupRun ((n₀++(c₁++n₁))++(c₂++n₂)) (evalState S))≠(1,xY k) := by
  rw [groupRun_append,cn_eval c₂ n₂ hc₂ h₂,project_basis_run,project_block]
  change basisRun (basisOf n₂)
    (lastBlock (project (rawLeadingMiddle n₀ c₁ n₁))
      (fPi (conjOf c₂).1) (fPi (conjOf c₂).2))≠(1,xY k)
  rw [raw_leading_eval n₀ c₁ n₁ h₀ hc₁ h₁]
  exact leading_relative_exclusion j k hj _ _ _ _ rel _ _ _

theorem raw_relative_two_words (j : ℤ) (hj : j%3≠0) (n₀ c₁ n₁ c₂ n₂ : List Move)
    (h₀ : NOnly n₀) (hc₁ : COnly c₁) (h₁ : NOnly n₁) (hc₂ : COnly c₂) (h₂ : NOnly n₂)
    (rel : relativeFirst c₁=fy^j) :
    wordRun ((n₀++(c₁++n₁))++(c₂++n₂)) S≠E3 ∧
    wordRun ((n₀++(c₁++n₁))++(c₂++n₂)) S≠D3 := by
  apply word_exclusion
  unfold ExcludesEndpoints
  rw [image_E3,image_D3]
  exact ⟨raw_relative_two_xy j 1 hj n₀ c₁ n₁ c₂ n₂ h₀ hc₁ h₁ hc₂ h₂ rel,
    raw_relative_two_xy j (-3) hj n₀ c₁ n₁ c₂ n₂ h₀ hc₁ h₁ hc₂ h₂ rel⟩

end
open Lean in
run_cmd do
  for d in [``leading_relative_exclusion,``raw_relative_two_xy,``raw_relative_two_words] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.YSeam
