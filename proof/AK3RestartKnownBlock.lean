import AK3RestartStep13

namespace AK3.RestartKnownBlock
open AK3.Class31Orbit (fQuot fPi fy)
open AK3.RestartBands (baseL)
open AK3.RestartHistory AK3.RestartFamily AK3.RestartCoset
open AK3.RestartFreeY (y_free)
open Verify.AtomicSemantics Verify.ReducedWords
open AK3.RestartStep13 (restartPair literal_frame)
noncomputable section

def nielsen14to26 : List Verify.AtomicSemantics.Move :=
  [.m4,.m3,.m1,.m5,.m1,.m0,.m1,.m1,.m5,.m1,.m0,.m2,.m0]

def conjugate27to37 : List Verify.AtomicSemantics.Move :=
  [.m9,.m9,.m9,.m7,.m8,.m8,.m8,.m8,.m13,.m13,.m11]

def then38to39 : List Verify.AtomicSemantics.Move := [.m4,.m11]

theorem pinned_ids :
    nielsen14to26.map moveId = [4,3,1,5,1,0,1,1,5,1,0,2,0] ∧
    conjugate27to37.map moveId = [9,9,9,7,8,8,8,8,13,13,11] ∧
    then38to39.map moveId = [4,11] := ⟨rfl,rfl,rfl⟩

def row26 : WordState :=
  (AK3.RestartP0.pReduced,[yLetter,yLetter,xLetter,xLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter])

def row37 : WordState :=
  (AK3.Class31Route.S.1,[xLetter,yLetter,yLetter,yLetter,XLetter,YLetter,xLetter])

def row39 : WordState :=
  (AK3.Class31Route.S.1,[yLetter,yLetter,yLetter,XLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,xLetter])

theorem exact_rows : wordRun nielsen14to26 restartPair = row26 ∧
    wordRun conjugate27to37 row26 = row37 ∧ wordRun then38to39 row37 = row39 := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

private def movesN : List AK3.RestartHistory.Move :=
  [.rightLeft,.leftDiv,.rightInv,.rightDiv,.rightInv,.leftInv,.rightInv,
   .rightInv,.rightDiv,.rightInv,.leftInv,.leftRight,.leftInv]

private def nrun : List AK3.RestartHistory.Move → Frame → Frame
  | [], f => f
  | m::ms, f => nrun ms (nielsen f m)

private theorem nrun_history (J : Subgroup fQuot) {s r : Frame}
    (h : History J s r) (m : List AK3.RestartHistory.Move) : History J s (nrun m r) := by
  induction m generalizing r with
  | nil => exact h
  | cons a b ih => exact ih (History.snoc h (Step.nl r a))

def tracked26 : Frame := nrun movesN (frame 0)

theorem nielsen_is_history (J : Subgroup fQuot) : History J (frame 0) tracked26 :=
  nrun_history J History.nil movesN

theorem tracked26_t : tracked26.t = 1 := rfl

theorem nielsen_trace : groupRun nielsen14to26 (actual (frame 0)) = actual tracked26 := by
  simp only [nielsen14to26,tracked26,movesN,nrun,nielsen_actual,groupRun,groupStep]

theorem tracked26_eval : actual tracked26 = evalState row26 := by
  rw [← nielsen_trace,← literal_frame,← eval_wordRun,exact_rows.1]

/-- Ordered products of successive left-conjugating letters, latest factor first. -/
def c1 : Verify.F :=
  Verify.y*Verify.y*Verify.y*Verify.y*Verify.X*Verify.Y*Verify.Y*Verify.Y
def c2 : Verify.F := Verify.X*Verify.Y*Verify.Y

theorem block_trace (f : Frame) :
    groupRun conjugate27to37 (actual f) = actual (reframe f c1 c2) := by
  rw [reframe_actual]
  apply Prod.ext <;>
    simp only [conjugate27to37,groupRun,groupStep,c1,c2,Verify.X,Verify.Y] <;> group
  · rw [show Verify.y^(3:ℤ) = Verify.y*Verify.y*Verify.y by
          rw [show (3:ℤ)=(3:ℕ) by rfl,zpow_natCast]
          simp [pow_succ]]
    simp only [mul_assoc]
  · rw [show Verify.y^(2:ℤ) = Verify.y*Verify.y by
          rw [show (2:ℤ)=(2:ℕ) by rfl,zpow_natCast]
          simp [pow_succ]]
    simp only [mul_assoc]

theorem reframe37_eval : actual (reframe tracked26 c1 c2) = evalState row37 := by
  rw [← block_trace,tracked26_eval,← eval_wordRun,exact_rows.2.1]

theorem block_delta : delta tracked26 c1 c2 =
    AK3.RestartP0.P0 * Verify.y^(-2:ℤ) := by
  unfold delta
  rw [tracked26_t]
  decide +kernel

theorem block_delta_image : fPi (delta tracked26 c1 c2) = fy^(-2:ℤ) := by
  rw [block_delta,map_mul,AK3.RestartP0.p_image,map_zpow,one_mul]
  rfl

private theorem base_power_forces_top (J : Subgroup fQuot) (hL : baseL ≤ J)
    (z : ℤ) (hz : z ≠ 0) (hm : fy^z ∈ J) : J = ⊤ := by
  by_contra h
  exact y_free J hL h (coset J 1) z hz ((rightPerm_base_iff J (fy^z)).2 hm)

theorem no_proper_grouped_delta (J : Subgroup fQuot) (hL : baseL ≤ J) (proper : J ≠ ⊤) :
    fPi (delta tracked26 c1 c2) ∉ J := by
  rw [block_delta_image]
  exact fun h => proper (base_power_forces_top J hL (-2) (by decide) h)

theorem grouped_delta_extension_is_full :
    baseL ⊔ Subgroup.closure {fPi (delta tracked26 c1 c2)} = ⊤ := by
  apply base_power_forces_top _ le_sup_left (-2) (by decide)
  rw [← block_delta_image]
  have h : Subgroup.closure {fPi (delta tracked26 c1 c2)} ≤
      baseL ⊔ Subgroup.closure {fPi (delta tracked26 c1 c2)} := le_sup_right
  exact h (Subgroup.subset_closure (Set.mem_singleton _))

theorem first_conjugation_trace :
    groupStep .m9 (actual tracked26) = actual (reframe tracked26 Verify.Y 1) := by
  rw [reframe_actual]
  apply Prod.ext
  · simp only [groupStep,Verify.Y,inv_inv]
  · simp only [groupStep,one_mul,inv_one,mul_one]

theorem first_delta : delta tracked26 Verify.Y 1 = Verify.y := by
  unfold delta Verify.Y
  rw [tracked26_t]
  simp only [inv_one,one_mul,inv_inv,mul_one]

theorem first_delta_image : fPi (delta tracked26 Verify.Y 1) = fy := congrArg fPi first_delta

theorem no_proper_elementary_delta (J : Subgroup fQuot) (hL : baseL ≤ J) (proper : J ≠ ⊤) :
    fPi (delta tracked26 Verify.Y 1) ∉ J := by
  rw [first_delta_image]
  intro h
  exact proper (base_power_forces_top J hL 1 (by decide) (by rw [zpow_one]; exact h))

theorem exact_prefix39 :
    groupRun (AK3.RestartStep13.prefix13 ++ nielsen14to26 ++ conjugate27to37 ++ then38to39)
      (evalState AK3.Class31Route.S) = evalState row39 := by
  rw [AK3.Class31Route.groupRun_append, AK3.Class31Route.groupRun_append,
    AK3.Class31Route.groupRun_append,AK3.RestartStep13.prefix13_frame,nielsen_trace,
    block_trace,reframe37_eval,← eval_wordRun,exact_rows.2.2]

theorem after39_not_E3 : evalState row39 ≠ evalState AK3.Class31Route.E3 := by
  intro h
  have hh := congrArg Prod.snd h
  exact (by decide +kernel : (evalState row39).2 ≠ (evalState AK3.Class31Route.E3).2) hh

end
open Lean in
run_cmd do
  for d in [``pinned_ids,``exact_rows,``nielsen_is_history,``tracked26_eval,``reframe37_eval,
      ``block_delta,``block_delta_image,``no_proper_grouped_delta,``grouped_delta_extension_is_full,
      ``first_conjugation_trace,``first_delta,``first_delta_image,``no_proper_elementary_delta,``exact_prefix39,``after39_not_E3] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartKnownBlock
