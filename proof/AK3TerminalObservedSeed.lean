import AK3RawP13Exact

namespace AK3.SeedTransfer
open AK3.Class31Orbit (fQuot fPi)
open AK3.RestartExit (project basisRun lastBlock xY xy_ne_one D3 image_E3 image_D3
  project_basis_run project_block rowsGroup)
open AK3.LeadingN (leadingMiddle)
open AK3.WeightedExit (r)
open AK3.PhaseThree (Returns movedBy gauge starts_inside_double normalizes_returns excludes_inside rawThreeList)
open AK3.Class31Route (E3 groupRun_append)
open AK3.RawCN (NOnly COnly basisOf n_run cn_eval)
open AK3.P13 (left right Family Separator leadingMiddle_seed_conj block_exact)
open Verify.AtomicSemantics (evalState eval_wordRun wordRun Move groupRun GroupState WordState)
noncomputable section

def Seed (p : WordState) (g : fQuot) : Prop :=
  project (evalState p)=(1,g*r*g⁻¹)

def relative (g : fQuot) (c : List Move) : fQuot :=
  g⁻¹ * AK3.YSeam.relativeFirst c * g

theorem relative_exact (g : fQuot) (c : List Move) :
    (left c*g)⁻¹*(right c*g)=relative g c := by
  unfold relative AK3.YSeam.relativeFirst left right
  group

def anchor (g : fQuot) (i : ℤ) (c : List Move) : fQuot :=
  (left c*g)*r^i

def middle (p : WordState) (n₀ c₁ n₁ : List Move) : GroupState :=
  groupRun (n₀++(c₁++n₁)) (evalState p)

theorem middle_exact (p : WordState) (g : fQuot) (seed : Seed p g)
    (n₀ c₁ n₁ : List Move) (hn₀ : NOnly n₀) (hc₁ : COnly c₁) (hn₁ : NOnly n₁) :
    project (middle p n₀ c₁ n₁)=
      leadingMiddle r (left c₁*g) (right c₁*g) (basisOf n₀) (basisOf n₁) := by
  unfold middle
  rw [groupRun_append,n_run n₀ hn₀,cn_eval c₁ n₁ hc₁ hn₁,
      project_basis_run,project_block,project_basis_run,show project (evalState p)=(1,g*r*g⁻¹) from seed]
  exact leadingMiddle_seed_conj r g (left c₁) (right c₁) (basisOf n₀) (basisOf n₁)

def secondDifference (g : fQuot) (i : ℤ) (c₁ c₂ : List Move) : fQuot :=
  movedBy (anchor g i c₁) (left c₂) (right c₂)

theorem second_offset (g : fQuot) (i : ℤ) (c₁ c₂ : List Move) :
    secondDifference g i c₁ c₂=(anchor g i c₁)⁻¹ * AK3.YSeam.relativeFirst c₂ * anchor g i c₁ := by
  unfold secondDifference movedBy AK3.YSeam.relativeFirst left right
  group

def Preserved (p : WordState) (g : fQuot) (J : Subgroup fQuot) (i : ℤ)
    (n₀ c₁ n₁ c₂ : List Move) : Prop :=
  Returns J (anchor g i c₁) (left c₂) (right c₂) (project (middle p n₀ c₁ n₁)) ∨
    secondDifference g i c₁ c₂∈Subgroup.normalizer J

private theorem first_inside (p : WordState) (g : fQuot) (seed : Seed p g)
    {J : Subgroup fQuot} {δ : fQuot} {i t : ℤ}
    (n₀ c₁ n₁ : List Move) (h₀ : NOnly n₀) (hc₁ : COnly c₁) (h₁ : NOnly n₁)
    (rel : relative g c₁=r^i*δ*r^t) (sep : Separator δ J) :
    rowsGroup (project (middle p n₀ c₁ n₁))≤gauge J (anchor g i c₁) := by
  rw [middle_exact p g seed n₀ c₁ n₁ h₀ hc₁ h₁]
  exact starts_inside_double J r δ _ _ i t sep.first sep.second ((relative_exact g c₁).trans rel) _ _

def twoList (n₀ c₁ n₁ c₂ n₂ : List Move) := (n₀++(c₁++n₁))++(c₂++n₂)

theorem projected_two (p : WordState) (g : fQuot) (seed : Seed p g)
    (f : Family) (i t k : ℤ) (n₀ c₁ n₁ c₂ n₂ : List Move)
    (h₀ : NOnly n₀) (hc₁ : COnly c₁) (h₁ : NOnly n₁) (hc₂ : COnly c₂) (h₂ : NOnly n₂)
    (rel : relative g c₁=r^i*f.core*r^t) :
    project (evalState (wordRun (twoList n₀ c₁ n₁ c₂ n₂) p))≠(1,xY k) := by
  rw [eval_wordRun,twoList,groupRun_append,block_exact _ c₂ n₂ hc₂ h₂]
  exact excludes_inside f.subgroup _ (anchor g i c₁) (left c₂) (right c₂) (xY k) (xy_ne_one k)
    (first_inside p g seed n₀ c₁ n₁ h₀ hc₁ h₁ rel f.separates) (f.separates.clean k) _

theorem projected_three (p : WordState) (g : fQuot) (seed : Seed p g)
    (f : Family) (i t k : ℤ) (n₀ c₁ n₁ c₂ n₂ c₃ n₃ : List Move)
    (h₀ : NOnly n₀) (hc₁ : COnly c₁) (h₁ : NOnly n₁) (hc₂ : COnly c₂) (h₂ : NOnly n₂)
    (hc₃ : COnly c₃) (h₃ : NOnly n₃) (rel : relative g c₁=r^i*f.core*r^t)
    (preserved : Preserved p g f.subgroup i n₀ c₁ n₁ c₂) :
    project (evalState (wordRun (rawThreeList n₀ c₁ n₁ c₂ n₂ c₃ n₃) p))≠(1,xY k) := by
  have start := first_inside p g seed n₀ c₁ n₁ h₀ hc₁ h₁ rel f.separates
  have keep : Returns f.subgroup (anchor g i c₁) (left c₂) (right c₂) (project (middle p n₀ c₁ n₁)) :=
    preserved.elim id (fun norm => normalizes_returns f.subgroup _ _ _ _ start norm)
  rw [eval_wordRun,rawThreeList,groupRun_append,block_exact _ c₃ n₃ hc₃ h₃,
    groupRun_append,block_exact _ c₂ n₂ hc₂ h₂]
  have sub := AK3.PhaseThree.keeps_inside f.subgroup (project (middle p n₀ c₁ n₁))
    (anchor g i c₁) (left c₂) (right c₂) start keep (basisOf n₂)
  exact excludes_inside f.subgroup _ _ (left c₃) (right c₃) (xY k) (xy_ne_one k) sub (f.separates.clean k) _

theorem literal_adapter (q : WordState)
    (h₁ : project (evalState q)≠(1,xY 1)) (h₂ : project (evalState q)≠(1,xY (-3))) :
    q≠E3 ∧ q≠D3 :=
  ⟨fun h => h₁ ((congrArg (fun p => project (evalState p)) h).trans image_E3),
   fun h => h₂ ((congrArg (fun p => project (evalState p)) h).trans image_D3)⟩

end
open Lean in
run_cmd do
  for d in [``relative_exact,``middle_exact,``second_offset,``projected_two,``projected_three,``literal_adapter] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.SeedTransfer
