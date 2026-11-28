import AK3RawP13Gauge

namespace AK3.P13
open AK3.Class31Orbit (fQuot fPi fy)
open AK3.RestartStep13 (restartPair prefix13 prefix13_word)
open AK3.RestartExit (project basisRun lastBlock xY xy_ne_one image_E3 image_D3 D3 project_basis_run project_block)
open AK3.LeadingN (leadingMiddle)
open AK3.WeightedExit (r rShift)
open AK3.PhaseThree (Returns movedBy gauge starts_inside_double normalizes_returns excludes_inside leading_three)
open AK3.Class31Route (S E3 groupRun_append)
open AK3.RawCN (NOnly COnly basisOf conjOf n_run cn_eval)
open Verify.AtomicSemantics (evalState wordRun Move groupRun GroupState WordState eval_wordRun)
noncomputable section

def left (c : List Move) : fQuot := fPi (conjOf c).1
def right (c : List Move) : fQuot := fPi (conjOf c).2

def relative (c : List Move) : fQuot := seedGauge⁻¹ * AK3.YSeam.relativeFirst c * seedGauge

theorem relative_exact (c : List Move) :
    (left c*seedGauge)⁻¹*(right c*seedGauge)=relative c := by
  unfold relative AK3.YSeam.relativeFirst left right
  group

def anchor (i : ℤ) (c : List Move) : fQuot := (left c*seedGauge)*r^i

def middle (n₀ c₁ n₁ : List Move) : GroupState :=
  groupRun (n₀++(c₁++n₁)) (evalState restartPair)

theorem middle_exact (n₀ c₁ n₁ : List Move) (hn₀ : NOnly n₀) (hc₁ : COnly c₁) (hn₁ : NOnly n₁) :
    project (middle n₀ c₁ n₁)=
      leadingMiddle r (left c₁*seedGauge) (right c₁*seedGauge) (basisOf n₀) (basisOf n₁) := by
  unfold middle
  rw [groupRun_append,n_run n₀ hn₀,cn_eval c₁ n₁ hc₁ hn₁,
      project_basis_run,project_block,project_basis_run,project_restartPair]
  exact leadingMiddle_seed_conj r seedGauge (left c₁) (right c₁) (basisOf n₀) (basisOf n₁)

theorem block_exact (p : GroupState) (cs ns : List Move) (hc : COnly cs) (hn : NOnly ns) :
    project (groupRun (cs++ns) p) = basisRun (basisOf ns) (lastBlock (project p) (left cs) (right cs)) := by
  rw [cn_eval cs ns hc hn,project_basis_run,project_block]
  rfl

structure Separator (δ : fQuot) (J : Subgroup fQuot) : Prop where
  first : r∈J
  second : δ*r*δ⁻¹∈J
  clean : ∀ (k e : ℤ), e≠0 → ∀ w : fQuot, w*(xY k)^e*w⁻¹∉J

private theorem seedL (u v : fQuot) : u∈Subgroup.closure ({u,v}:Set fQuot) :=
  Subgroup.subset_closure (Set.mem_insert _ _)
private theorem seedR (u v : fQuot) : v∈Subgroup.closure ({u,v}:Set fQuot) :=
  Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))

theorem y_separator (j : ℤ) : Separator (fy^j) (AK3.YSeam.K j) :=
  ⟨seedL r (rShift j),seedR r (rShift j),AK3.YCycle.no_target_in_K_all j⟩

theorem pinchfree_separator (δ : AK3.YBoundary.Relative) (d : δ.Good) :
    Separator δ.value (AK3.YBoundary.K δ) :=
  ⟨seedL r _,seedR r _,AK3.YBoundary.no_target_in_K δ d⟩

def secondDifference (i : ℤ) (c₁ c₂ : List Move) : fQuot :=
  movedBy (anchor i c₁) (left c₂) (right c₂)

def Preserved (J : Subgroup fQuot) (i : ℤ) (n₀ c₁ n₁ c₂ : List Move) : Prop :=
  Returns J (anchor i c₁) (left c₂) (right c₂) (project (middle n₀ c₁ n₁)) ∨
    secondDifference i c₁ c₂∈Subgroup.normalizer J

private theorem first_inside {J : Subgroup fQuot} {δ : fQuot} {i t : ℤ}
    (n₀ c₁ n₁ : List Move) (h₀ : NOnly n₀) (hc₁ : COnly c₁) (h₁ : NOnly n₁)
    (rel : relative c₁=r^i*δ*r^t) (sep : Separator δ J) :
    AK3.RestartExit.rowsGroup (project (middle n₀ c₁ n₁))≤gauge J (anchor i c₁) := by
  rw [middle_exact n₀ c₁ n₁ h₀ hc₁ h₁]
  exact starts_inside_double J r δ _ _ i t sep.first sep.second ((relative_exact c₁).trans rel) _ _

theorem projected_two {J : Subgroup fQuot} {δ : fQuot} {i t : ℤ} (k : ℤ)
    (n₀ c₁ n₁ c₂ n₂ : List Move)
    (h₀ : NOnly n₀) (hc₁ : COnly c₁) (h₁ : NOnly n₁) (hc₂ : COnly c₂) (h₂ : NOnly n₂)
    (rel : relative c₁=r^i*δ*r^t) (sep : Separator δ J) :
    project (groupRun ((n₀++(c₁++n₁))++(c₂++n₂)) (evalState restartPair))≠(1,xY k) := by
  rw [groupRun_append,block_exact _ c₂ n₂ hc₂ h₂]
  exact excludes_inside J _ (anchor i c₁) (left c₂) (right c₂) (xY k) (xy_ne_one k)
    (first_inside n₀ c₁ n₁ h₀ hc₁ h₁ rel sep) (sep.clean k) _

theorem projected_three {J : Subgroup fQuot} {δ : fQuot} {i t : ℤ} (k : ℤ)
    (n₀ c₁ n₁ c₂ n₂ c₃ n₃ : List Move)
    (h₀ : NOnly n₀) (hc₁ : COnly c₁) (h₁ : NOnly n₁) (hc₂ : COnly c₂) (h₂ : NOnly n₂)
    (hc₃ : COnly c₃) (h₃ : NOnly n₃) (rel : relative c₁=r^i*δ*r^t) (sep : Separator δ J)
    (preserved : Preserved J i n₀ c₁ n₁ c₂) :
    project (groupRun (AK3.PhaseThree.rawThreeList n₀ c₁ n₁ c₂ n₂ c₃ n₃) (evalState restartPair))≠(1,xY k) := by
  have start := first_inside n₀ c₁ n₁ h₀ hc₁ h₁ rel sep
  have keep : Returns J (anchor i c₁) (left c₂) (right c₂) (project (middle n₀ c₁ n₁)) :=
    preserved.elim id (fun norm => normalizes_returns J _ _ _ _ start norm)
  unfold AK3.PhaseThree.rawThreeList
  rw [groupRun_append,block_exact _ c₃ n₃ hc₃ h₃]
  rw [groupRun_append,block_exact _ c₂ n₂ hc₂ h₂]
  have sub := AK3.PhaseThree.keeps_inside J (project (middle n₀ c₁ n₁)) (anchor i c₁)
    (left c₂) (right c₂) start keep (basisOf n₂)
  exact excludes_inside J _ _ (left c₃) (right c₃) (xY k) (xy_ne_one k) sub (sep.clean k) _

private theorem word_append (a b : List Move) (p : WordState) :
    wordRun (a++b) p=wordRun b (wordRun a p) := by
  induction a generalizing p with
  | nil => rfl
  | cons m a ih => exact ih _

theorem literal_prefix_exclusion (suffix : List Move)
    (hE : project (groupRun suffix (evalState restartPair))≠(1,xY 1))
    (hD : project (groupRun suffix (evalState restartPair))≠(1,xY (-3))) :
    wordRun (prefix13++suffix) S≠E3 ∧ wordRun (prefix13++suffix) S≠D3 := by
  rw [word_append,prefix13_word]
  rw [←eval_wordRun] at hE hD
  exact ⟨fun e => hE ((congrArg (fun p => project (evalState p)) e).trans image_E3),
    fun e => hD ((congrArg (fun p => project (evalState p)) e).trans image_D3)⟩

end
open Lean in
run_cmd do
  for d in [``relative_exact,``middle_exact,``y_separator,``pinchfree_separator,
    ``projected_two,``projected_three,``literal_prefix_exclusion] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"

end AK3.P13
