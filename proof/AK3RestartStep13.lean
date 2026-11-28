import AK3RestartAllLiteral

namespace AK3.RestartStep13
open Verify.AtomicSemantics
open AK3.Class31Orbit (fQuot)
open AK3.RestartBands (baseL)
open AK3.RestartHistory AK3.RestartFamily
open AK3.RestartLastTwo.LabelExclusion (rawTarget)
open AK3.RestartAllLiteral (actual_history_classification)
noncomputable section

/-- Fixed literal chronology, move IDs from Git 07199e46c1b155cd06bb60a9b7fd545099e76d7e. -/
def prefix13 : List Verify.AtomicSemantics.Move :=
  [.m6,.m11,.m11,.m12,.m12,.m12,.m12,.m12,.m10,.m5,.m13,.m13,.m13]

def restartPair : WordState := (AK3.RestartP0.pReduced,AK3.RestartP0.qReduced)

theorem prefix13_ids : prefix13.map moveId = [6,11,11,12,12,12,12,12,10,5,13,13,13] := rfl

theorem prefix13_word : wordRun prefix13 AK3.Class31Route.S = restartPair := by
  decide +kernel

theorem literal_frame : evalState restartPair = actual (frame 0) := by
  rw [frame_zero,AK3.RestartP0.initial_actual]
  have h:=AK3.RestartP0.reduced_pair
  unfold restartPair evalState
  rw [← congrArg Prod.fst h,← congrArg Prod.snd h]
  simp only [FreeGroup.mk_toWord]

theorem prefix13_frame : groupRun prefix13 (evalState AK3.Class31Route.S) = actual (frame 0) :=
  (eval_wordRun _ _).symm.trans ((congrArg evalState prefix13_word).trans literal_frame)

theorem excludes_shear_entry (J : Subgroup fQuot) (hL : baseL ≤ J) (hp : J ≠ ⊤)
    (s : Frame) (hh : History J (frame 0) s) (g : Verify.F)
    (k e : ℤ) (he : e ≠ 0) :
    g*(zWord k)^e*g⁻¹ ∉ Subgroup.closure {(actual s).1,(actual s).2} := by
  have hz : zWord k = rawTarget k (-1) 1 := by
    simp only [zWord,rawTarget,zpow_one]
  rw [hz]
  intro hw
  have hh' := (actual_history_classification J hL hp 0 k (-1) 1 s hh g e he hw).2
  rcases hh' with h | h <;> omega

theorem E3_second : (evalState AK3.Class31Route.E3).2 = rawTarget 0 (-4) 4 := by
  decide +kernel

theorem excludes_E3_second (J : Subgroup fQuot) (hL : baseL ≤ J) (hp : J ≠ ⊤)
    (s : Frame) (hh : History J (frame 0) s) (g : Verify.F)
    (e : ℤ) (he : e ≠ 0) :
    g*((evalState AK3.Class31Route.E3).2)^e*g⁻¹ ∉ Subgroup.closure {(actual s).1,(actual s).2} := by
  rw [E3_second]
  intro hw
  have hh' := (actual_history_classification J hL hp 0 0 (-4) 4 s hh g e he hw).2
  rcases hh' with h | h <;> omega

end
open Lean in
run_cmd do
  for d in [``prefix13_ids,``prefix13_word,``literal_frame,``prefix13_frame,``excludes_shear_entry,
      ``E3_second,``excludes_E3_second] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartStep13
