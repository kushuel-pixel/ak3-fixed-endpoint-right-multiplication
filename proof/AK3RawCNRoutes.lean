import AK3RawCN
import AK3WeightedExitThreeControls

namespace AK3.RawCN
open Verify.AtomicSemantics (Move groupRun GroupState WordState wordRun evalState eval_wordRun)
open AK3.RestartExit (basisRun lastBlock project D3 ExcludesEndpoints)
open AK3.WeightedExit (firstGap secondBlock HasSurvivingRow SignedNielsen)
open AK3.Class31Route (S E3 groupRun_append)
noncomputable section

theorem cn_eval (c n : List Move) (hc : COnly c) (hn : NOnly n) (p : GroupState) :
    groupRun (c++n) p=basisRun (basisOf n) (lastBlock p (conjOf c).1 (conjOf c).2) := by
  rw [groupRun_append,c_run c hc,n_run n hn]

theorem two_eval (c₁ n₁ c₂ n₂ : List Move) (hc₁ : COnly c₁) (hn₁ : NOnly n₁)
    (hc₂ : COnly c₂) (hn₂ : NOnly n₂) (p : GroupState) :
    groupRun ((c₁++n₁)++(c₂++n₂)) p =
      basisRun (basisOf n₂) (lastBlock
        (basisRun (basisOf n₁) (lastBlock p (conjOf c₁).1 (conjOf c₁).2))
        (conjOf c₂).1 (conjOf c₂).2) := by
  rw [groupRun_append,cn_eval c₁ n₁ hc₁ hn₁,cn_eval c₂ n₂ hc₂ hn₂]

theorem raw_two_blocks (c₁ n₁ c₂ n₂ : List Move) (hc₁ : COnly c₁) (hn₁ : NOnly n₁)
    (hc₂ : COnly c₂) (hn₂ : NOnly n₂) :
    ExcludesEndpoints (project (groupRun ((c₁++n₁)++(c₂++n₂)) (evalState S))) := by
  rw [two_eval c₁ n₁ c₂ n₂ hc₁ hn₁ hc₂ hn₂]
  exact AK3.WeightedExit.two_arbitrary_blocks_before_E3_D3 _ _ _ _ _ _

def rawFirst (c n : List Move) : GroupState := groupRun (c++n) (evalState S)

def rawSecondBlock (c₁ n₁ c₂ : List Move) : GroupState :=
  groupRun c₂ (rawFirst c₁ n₁)

theorem first_eval (c n : List Move) (hc : COnly c) (hn : NOnly n) :
    rawFirst c n=firstGap (conjOf c).1 (conjOf c).2 (basisOf n) := by
  exact cn_eval c n hc hn (evalState S)

theorem second_eval (c n d : List Move) (hc : COnly c) (hn : NOnly n) (hd : COnly d) :
    rawSecondBlock c n d =
      secondBlock (conjOf c).1 (conjOf c).2 (conjOf d).1 (conjOf d).2 (basisOf n) := by
  unfold rawSecondBlock secondBlock
  rw [first_eval c n hc hn,c_run d hd]

theorem three_eval (c₁ n₁ c₂ n₂ c₃ n₃ : List Move) (hc₁ : COnly c₁) (hn₁ : NOnly n₁)
    (hc₂ : COnly c₂) (hn₂ : NOnly n₂) (hc₃ : COnly c₃) (hn₃ : NOnly n₃) :
    groupRun (((c₁++n₁)++(c₂++n₂))++(c₃++n₃)) (evalState S) =
      basisRun (basisOf n₃) (lastBlock
        (basisRun (basisOf n₂)
          (secondBlock (conjOf c₁).1 (conjOf c₁).2 (conjOf c₂).1 (conjOf c₂).2 (basisOf n₁)))
        (conjOf c₃).1 (conjOf c₃).2) := by
  rw [groupRun_append,two_eval c₁ n₁ c₂ n₂ hc₁ hn₁ hc₂ hn₂,cn_eval c₃ n₃ hc₃ hn₃]
  rfl

theorem raw_three_trivial (c₁ n₁ c₂ n₂ c₃ n₃ : List Move) (hc₁ : COnly c₁) (hn₁ : NOnly n₁)
    (hc₂ : COnly c₂) (hn₂ : NOnly n₂) (hc₃ : COnly c₃) (hn₃ : NOnly n₃)
    (h : (project (rawFirst c₁ n₁)).1=1 ∨ (project (rawFirst c₁ n₁)).2=1) :
    ExcludesEndpoints (project (groupRun (((c₁++n₁)++(c₂++n₂))++(c₃++n₃)) (evalState S))) := by
  rw [first_eval c₁ n₁ hc₁ hn₁] at h
  rw [three_eval c₁ n₁ c₂ n₂ c₃ n₃ hc₁ hn₁ hc₂ hn₂ hc₃ hn₃]
  exact AK3.WeightedExit.three_blocks_trivial_first_gap _ _ _ _ _ _ _ _ _ h

theorem raw_three_survivor (c₁ n₁ c₂ n₂ c₃ n₃ : List Move) (hc₁ : COnly c₁) (hn₁ : NOnly n₁)
    (hc₂ : COnly c₂) (hn₂ : NOnly n₂) (hc₃ : COnly c₃) (hn₃ : NOnly n₃)
    (h : HasSurvivingRow (project (rawSecondBlock c₁ n₁ c₂))
      (project (groupRun n₂ (rawSecondBlock c₁ n₁ c₂)))) :
    ExcludesEndpoints (project (groupRun (((c₁++n₁)++(c₂++n₂))++(c₃++n₃)) (evalState S))) := by
  rw [second_eval c₁ n₁ c₂ hc₁ hn₁ hc₂,n_run n₂ hn₂] at h
  rw [three_eval c₁ n₁ c₂ n₂ c₃ n₃ hc₁ hn₁ hc₂ hn₂ hc₃ hn₃]
  exact AK3.WeightedExit.three_blocks_surviving_row _ _ _ _ _ _ _ _ _ h

def InvOnly (ms : List Move) : Prop := ∀ m∈ms, Verify.AtomicSemantics.moveId m < 2

theorem raw_inv_signed (ms : List Move) (h : InvOnly ms) : SignedNielsen (basisOf ms) := by
  induction ms with
  | nil => exact .nil
  | cons m ms ih =>
    have hh := ih (fun x hx => h x (List.mem_cons_of_mem m hx))
    have a := h m (List.mem_cons_self ..)
    cases m <;> first
      | exact .left hh
      | exact .right hh
      | simp [Verify.AtomicSemantics.moveId] at a

/-- Unlike the basis-level signed-gap statement, this raw proof allows
inversions only, not a fictitious raw swap. -/
theorem raw_three_inv (c₁ n₁ c₂ n₂ c₃ n₃ : List Move) (hc₁ : COnly c₁) (hn₁ : NOnly n₁)
    (hc₂ : COnly c₂) (h₂ : InvOnly n₂) (hc₃ : COnly c₃) (hn₃ : NOnly n₃) :
    ExcludesEndpoints (project (groupRun (((c₁++n₁)++(c₂++n₂))++(c₃++n₃)) (evalState S))) := by
  have hn₂ : NOnly n₂ := fun m hm => (h₂ m hm).trans (by decide)
  rw [three_eval c₁ n₁ c₂ n₂ c₃ n₃ hc₁ hn₁ hc₂ hn₂ hc₃ hn₃]
  exact AK3.WeightedExit.three_blocks_signed_second_gap _ _ _ _ _ _ _ _ _ (raw_inv_signed n₂ h₂)

theorem word_exclusion (ms : List Move)
    (h : ExcludesEndpoints (project (groupRun ms (evalState S)))) :
    wordRun ms S ≠ E3 ∧ wordRun ms S ≠ D3 := by
  rw [←eval_wordRun] at h
  exact ⟨fun e => h.1 (congrArg (fun w => project (evalState w)) e),
    fun e => h.2 (congrArg (fun w => project (evalState w)) e)⟩

theorem raw_two_blocks_words (c₁ n₁ c₂ n₂ : List Move) (hc₁ : COnly c₁) (hn₁ : NOnly n₁)
    (hc₂ : COnly c₂) (hn₂ : NOnly n₂) :
    wordRun ((c₁++n₁)++(c₂++n₂)) S ≠ E3 ∧ wordRun ((c₁++n₁)++(c₂++n₂)) S ≠ D3 :=
  word_exclusion _ (raw_two_blocks c₁ n₁ c₂ n₂ hc₁ hn₁ hc₂ hn₂)

end
open Lean in
run_cmd do
  for d in [``cn_eval,``two_eval,``raw_two_blocks,``first_eval,``second_eval,``three_eval,
    ``raw_three_trivial,``raw_three_survivor,``raw_inv_signed,``raw_three_inv,
    ``word_exclusion,``raw_two_blocks_words] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RawCN
