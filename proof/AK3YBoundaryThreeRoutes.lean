import AK3YBoundaryThreeTyped

namespace AK3.PhaseThree
open AK3.Class31Orbit (fQuot fPi fy)
open AK3.LeadingN (leadingMiddle)
open AK3.WeightedExit (r rShift)
open AK3.YSeam (relativeFirst)
open AK3.RestartExit (basisRun lastBlock xY xy_ne_one project project_basis_run project_block
    D3 ExcludesEndpoints image_E3 image_D3)
open AK3.Class31Route (S E3 groupRun_append)
open AK3.RawCN (NOnly COnly conjOf basisOf cn_eval rawLeadingMiddle raw_leading_eval word_exclusion)
open Verify.AtomicSemantics (Move groupRun wordRun evalState)
noncomputable section

def rawAnchor (i : ℤ) (c₁ : List Move) : fQuot := fPi (conjOf c₁).1*r^i

def rawSecondDifference (i : ℤ) (c₁ c₂ : List Move) : fQuot :=
  movedBy (rawAnchor i c₁) (fPi (conjOf c₂).1) (fPi (conjOf c₂).2)

def RawReturns (J : Subgroup fQuot) (i : ℤ) (n₀ c₁ n₁ c₂ : List Move) : Prop :=
  Returns J (rawAnchor i c₁) (fPi (conjOf c₂).1) (fPi (conjOf c₂).2)
    (project (rawLeadingMiddle n₀ c₁ n₁))

theorem raw_normalizes_returns (J : Subgroup fQuot) (δ : fQuot) (i t : ℤ)
    (n₀ c₁ n₁ c₂ : List Move) (h₀ : NOnly n₀) (hc₁ : COnly c₁) (h₁ : NOnly n₁)
    (hr : relativeFirst c₁=r^i*δ*r^t) (hs : r∈J) (ht : δ*r*δ⁻¹∈J)
    (norm : rawSecondDifference i c₁ c₂∈Subgroup.normalizer J) :
    RawReturns J i n₀ c₁ n₁ c₂ := by
  apply normalizes_returns J _ _ _ _ _ norm
  rw [raw_leading_eval n₀ c₁ n₁ h₀ hc₁ h₁]
  exact starts_inside_double J r δ _ _ i t hs ht hr _ _

def rawThreeList (n₀ c₁ n₁ c₂ n₂ c₃ n₃ : List Move) : List Move :=
  (((n₀++(c₁++n₁))++(c₂++n₂))++(c₃++n₃))

theorem raw_three_xy (J : Subgroup fQuot) (δ : fQuot) (i t k : ℤ)
    (n₀ c₁ n₁ c₂ n₂ c₃ n₃ : List Move)
    (h₀ : NOnly n₀) (hc₁ : COnly c₁) (h₁ : NOnly n₁) (hc₂ : COnly c₂)
    (h₂ : NOnly n₂) (hc₃ : COnly c₃) (h₃ : NOnly n₃)
    (hr : relativeFirst c₁=r^i*δ*r^t) (hs : r∈J) (ht : δ*r*δ⁻¹∈J)
    (ret : RawReturns J i n₀ c₁ n₁ c₂)
    (sep : ∀ (e : ℤ), e≠0 → ∀ w : fQuot, w*(xY k)^e*w⁻¹∉J) :
    project (groupRun (rawThreeList n₀ c₁ n₁ c₂ n₂ c₃ n₃) (evalState S))≠(1,xY k) := by
  unfold rawThreeList
  rw [groupRun_append,cn_eval c₃ n₃ hc₃ h₃,project_basis_run,project_block]
  rw [groupRun_append,cn_eval c₂ n₂ hc₂ h₂,project_basis_run,project_block]
  change basisRun (basisOf n₃) (lastBlock
    (basisRun (basisOf n₂) (lastBlock (project (rawLeadingMiddle n₀ c₁ n₁))
      (fPi (conjOf c₂).1) (fPi (conjOf c₂).2))) (fPi (conjOf c₃).1) (fPi (conjOf c₃).2))≠(1,xY k)
  unfold RawReturns at ret
  rw [raw_leading_eval n₀ c₁ n₁ h₀ hc₁ h₁] at ret ⊢
  exact leading_three r δ _ _ _ _ _ _ (xY k) i t hs ht hr (xy_ne_one k) sep _ _ _ _ ret

theorem raw_three_words (J : Subgroup fQuot) (δ : fQuot) (i t : ℤ)
    (n₀ c₁ n₁ c₂ n₂ c₃ n₃ : List Move)
    (h₀ : NOnly n₀) (hc₁ : COnly c₁) (h₁ : NOnly n₁) (hc₂ : COnly c₂)
    (h₂ : NOnly n₂) (hc₃ : COnly c₃) (h₃ : NOnly n₃)
    (hr : relativeFirst c₁=r^i*δ*r^t) (hs : r∈J) (ht : δ*r*δ⁻¹∈J)
    (condition : RawReturns J i n₀ c₁ n₁ c₂ ∨ rawSecondDifference i c₁ c₂∈Subgroup.normalizer J)
    (sep : ∀ (k e : ℤ), e≠0 → ∀ w : fQuot, w*(xY k)^e*w⁻¹∉J) :
    wordRun (rawThreeList n₀ c₁ n₁ c₂ n₂ c₃ n₃) S≠E3 ∧
    wordRun (rawThreeList n₀ c₁ n₁ c₂ n₂ c₃ n₃) S≠D3 := by
  have ret := condition.elim id (raw_normalizes_returns J δ i t n₀ c₁ n₁ c₂ h₀ hc₁ h₁ hr hs ht)
  apply word_exclusion
  unfold ExcludesEndpoints
  rw [image_E3,image_D3]
  exact ⟨raw_three_xy J δ i t 1 n₀ c₁ n₁ c₂ n₂ c₃ n₃ h₀ hc₁ h₁ hc₂ h₂ hc₃ h₃ hr hs ht ret (sep 1),
    raw_three_xy J δ i t (-3) n₀ c₁ n₁ c₂ n₂ c₃ n₃ h₀ hc₁ h₁ hc₂ h₂ hc₃ h₃ hr hs ht ret (sep (-3))⟩

private theorem seedL (u v : fQuot) : u∈Subgroup.closure ({u,v}:Set fQuot) :=
  Subgroup.subset_closure (Set.mem_insert _ _)
private theorem seedR (u v : fQuot) : v∈Subgroup.closure ({u,v}:Set fQuot) :=
  Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))

theorem raw_three_pinchfree_words (δ : AK3.YBoundary.Relative) (hd : δ.Good) (i t : ℤ)
    (n₀ c₁ n₁ c₂ n₂ c₃ n₃ : List Move)
    (h₀ : NOnly n₀) (hc₁ : COnly c₁) (h₁ : NOnly n₁) (hc₂ : COnly c₂)
    (h₂ : NOnly n₂) (hc₃ : COnly c₃) (h₃ : NOnly n₃)
    (hr : relativeFirst c₁=r^i*δ.value*r^t)
    (condition : RawReturns (AK3.YBoundary.K δ) i n₀ c₁ n₁ c₂ ∨
      rawSecondDifference i c₁ c₂∈Subgroup.normalizer (AK3.YBoundary.K δ)) :
    wordRun (rawThreeList n₀ c₁ n₁ c₂ n₂ c₃ n₃) S≠E3 ∧
    wordRun (rawThreeList n₀ c₁ n₁ c₂ n₂ c₃ n₃) S≠D3 :=
  raw_three_words _ _ i t n₀ c₁ n₁ c₂ n₂ c₃ n₃ h₀ hc₁ h₁ hc₂ h₂ hc₃ h₃ hr
    (seedL r _) (seedR r _) condition (AK3.YBoundary.no_target_in_K δ hd)

theorem raw_three_y_words (i j t : ℤ) (n₀ c₁ n₁ c₂ n₂ c₃ n₃ : List Move)
    (h₀ : NOnly n₀) (hc₁ : COnly c₁) (h₁ : NOnly n₁) (hc₂ : COnly c₂)
    (h₂ : NOnly n₂) (hc₃ : COnly c₃) (h₃ : NOnly n₃)
    (hr : relativeFirst c₁=r^i*fy^j*r^t)
    (condition : RawReturns (AK3.YSeam.K j) i n₀ c₁ n₁ c₂ ∨
      rawSecondDifference i c₁ c₂∈Subgroup.normalizer (AK3.YSeam.K j)) :
    wordRun (rawThreeList n₀ c₁ n₁ c₂ n₂ c₃ n₃) S≠E3 ∧
    wordRun (rawThreeList n₀ c₁ n₁ c₂ n₂ c₃ n₃) S≠D3 :=
  raw_three_words _ _ i t n₀ c₁ n₁ c₂ n₂ c₃ n₃ h₀ hc₁ h₁ hc₂ h₂ hc₃ h₃ hr
    (seedL r (rShift j)) (seedR r (rShift j)) condition (AK3.YCycle.no_target_in_K_all j)

end
open Lean in
run_cmd do
  for d in [``raw_normalizes_returns,``raw_three_xy,``raw_three_words,
    ``raw_three_pinchfree_words,``raw_three_y_words] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"

end AK3.PhaseThree
