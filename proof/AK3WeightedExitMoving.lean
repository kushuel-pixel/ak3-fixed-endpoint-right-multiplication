import AK3WeightedExitHistory

namespace AK3.WeightedExit
open AK3.Class31Orbit (fQuot fNormal fPi fx fy)
open AK3.RestartHistory
open Verify.AtomicSemantics
noncomputable section

def Fixes (g : fQuot) (p : State) : Prop := run (quotientAction g) p=p

theorem fixes_transport (u d : fQuot) (p : State) :
    Fixes (d*u*d⁻¹) p ↔ Fixes u (run (quotientAction d) p) := by
  unfold Fixes
  rw [map_mul,map_mul,map_inv,run_mul,run_mul]
  constructor
  · intro h
    have hi := congrArg (run (quotientAction d)) h
    have eq := run_inv_cancel (quotientAction d)⁻¹ (run (quotientAction u) (run (quotientAction d) p))
    rw [inv_inv] at eq
    exact eq.symm.trans hi
  · intro h
    rw [h,run_inv_cancel]

def CommonFix (r : Frame) (p : State) : Prop := Fixes (fPi r.u) p ∧ Fixes (fPi r.v) p

theorem reframe_overlap (r : Frame) (a b : Verify.F) (p : State) :
    CommonFix (reframe r a b) p ↔
      Fixes (fPi r.u) p ∧ Fixes (fPi r.v) (run (quotientAction (fPi (delta r a b))) p) := by
  simp only [CommonFix,reframe,map_mul,map_inv,fixes_transport]

private theorem point_mul {u v : fQuot} {p : State} (hu : Fixes u p) (hv : Fixes v p) :
    Fixes (u*v) p := by
  unfold Fixes at *
  rw [map_mul,run_mul,hu,hv]

private theorem point_inv {u : fQuot} {p : State} (hu : Fixes u p) : Fixes u⁻¹ p := by
  unfold Fixes at *
  conv_lhs => rw [←hu]
  rw [map_inv,run_inv_cancel]

theorem nielsen_fix (r : Frame) (m : AK3.RestartHistory.Move) (p : State) (h : CommonFix r p) :
    CommonFix (nielsen r m) p := by
  cases m <;> simp only [CommonFix,nielsen,map_inv,map_mul]
  · exact ⟨point_inv h.1,h.2⟩
  · exact ⟨h.1,point_inv h.2⟩
  · exact ⟨point_mul h.1 h.2,h.2⟩
  · exact ⟨h.1,point_mul h.2 h.1⟩
  · exact ⟨point_mul h.1 (point_inv h.2),h.2⟩
  · exact ⟨h.1,point_mul h.2 (point_inv h.1)⟩
  · exact ⟨h.2,h.1⟩

/-- A conjugation removes the old base constraint: a new point is allowed if
the first row fixes it and its delta-shift is fixed by the second row. -/
inductive MovingHistory (s : Frame) : Frame → Prop
  | nil : MovingHistory s s
  | nl {r : Frame} : MovingHistory s r → (m : AK3.RestartHistory.Move) → MovingHistory s (nielsen r m)
  | cc {r : Frame} : MovingHistory s r → (a b : Verify.F) →
      (∃ p : State, Fixes (fPi r.u) p ∧
        Fixes (fPi r.v) (run (quotientAction (fPi (delta r a b))) p)) →
      MovingHistory s (reframe r a b)

theorem moving_keeps {s r : Frame} (h : MovingHistory s r)
    (hs : ∃ p : State, CommonFix s p) : ∃ p : State, CommonFix r p := by
  induction h with
  | nil => exact hs
  | nl _ m ih =>
    obtain ⟨p,hp⟩ := ih
    exact ⟨p,nielsen_fix _ m p hp⟩
  | cc _ a b e _ =>
    obtain ⟨p,hp⟩ := e
    exact ⟨p,(reframe_overlap _ a b p).mpr hp⟩

theorem old_to_moving {r : Frame} (h : History baseStabilizer startingS r) :
    MovingHistory startingS r := by
  induction h with
  | nil => exact .nil
  | snoc prevHist next ih =>
    cases next with
    | nl m => exact .nl ih m
    | cc a b hd =>
      have prev := keeps_invariant prevHist startingS_fixed
      have hk := kernel_conj hd prev.2
      refine .cc ih a b ⟨base0,prev.1,?_⟩
      exact (fixes_transport _ _ _).mp hk

theorem start_left_trivial : fPi startingS.u=1 := by
  change fPi AK3.Class31Entry.f=1
  exact (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure (Set.mem_singleton _))

theorem arbitrary_initial_jump (a b : Verify.F) :
    MovingHistory startingS (reframe startingS a b) := by
  let d := quotientAction (fPi (delta startingS a b))
  apply MovingHistory.cc .nil a b
  refine ⟨run d⁻¹ base0,?_,?_⟩
  · rw [start_left_trivial]
    unfold Fixes
    rw [map_one,run_one]
  · change Fixes (fPi startingS.v) (run d (run d⁻¹ base0))
    rw [←run_mul,inv_mul_cancel,run_one]
    exact startingS_fixed.2

theorem concrete_y_jump :
    MovingHistory startingS (reframe startingS 1 Verify.y) ∧
    fPi (delta startingS 1 Verify.y) ∉ baseStabilizer ∧
    CommonFix (reframe startingS 1 Verify.y) ((0,-1),0) := by
  have hd : fPi (delta startingS 1 Verify.y)=fy := by
    simp [delta,startingS,AK3.Class31Orbit.fy]
  refine ⟨arbitrary_initial_jump 1 Verify.y,hd ▸ y_not_stabilizer,?_⟩
  apply (reframe_overlap _ _ _ _).mpr
  refine ⟨?_,?_⟩
  · unfold Fixes
    rw [start_left_trivial,map_one,run_one]
  · have hu : run (quotientAction fy) ((0,-1),0)=base0 := by
      rw [quotient_y]
      decide +kernel
    rw [hd,hu]
    exact startingS_fixed.2
end
open Lean in
run_cmd do
  for d in [``fixes_transport,``reframe_overlap,``nielsen_fix,``moving_keeps,``old_to_moving,
    ``start_left_trivial,``arbitrary_initial_jump,``concrete_y_jump] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.WeightedExit
