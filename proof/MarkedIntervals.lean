import FaceCoordinates

namespace AK3.SSeven.Curvature

/-- The inputs describe signed face readings on the original (uncompressed)
darts. The reducedness field is a local prohibition of matching inverse
face positions, not a hypothesis about the compressed overlap catalogue. -/
structure MarkedRelativeMap {D : Type} (S : DartPerms D) (R : Retains S) where
  read : D → Corner
  support : ∀ d, supportedCorner (read d)
  face_step : ∀ d, read (S.forward d) = advanceCorner (read d) 1
  face_period : ∀ d, alongDarts S d (faceSize (read d)) = d
  vertex_factor : D → Fin 2
  factor_at : ∀ d, factorAt (read d) = some (vertex_factor d)
  factor_same : ∀ d, vertex_factor (S.vertex d) = vertex_factor d
  reduced_edge : ∀ d, read d ≠ reverseRay (read (S.vertex d))
  cancel_at_removed : ∀ d, ¬R.keep d →
    (turnPower (read d) 0 + turnPower (read (S.vertex d)) 0) % 5 = 0

theorem MarkedRelativeMap.forward_read {D : Type} {S : DartPerms D} {R : Retains S}
    (M : MarkedRelativeMap S R) (d : D) (k : Nat) :
    M.read (alongDarts S d k) = advanceCorner (M.read d) k := by
  induction k with
  | zero => exact (advance_zero (M.support d)).symm
  | succ k ih => rw [alongDarts_succ,M.face_step,ih,advance_succ]

theorem MarkedRelativeMap.backward_step {D : Type} {S : DartPerms D} {R : Retains S}
    (M : MarkedRelativeMap S R) (d : D) :
    reverseRay (M.read (S.forward.symm d)) = advanceCorner (reverseRay (M.read d)) 1 := by
  have h := M.face_step (S.forward.symm d)
  rw [S.forward.apply_symm_apply] at h
  rw [h]
  exact (advance_reverse_one (M.support (S.forward.symm d))).symm

theorem MarkedRelativeMap.other_read {D : Type} {S : DartPerms D} {R : Retains S}
    (M : MarkedRelativeMap S R) {d : D} {n : Nat} (P : ReturnInterval R d n)
    (k : Nat) (lt : k < n) :
    reverseRay (M.read (S.vertex (alongDarts S d k))) =
    advanceCorner (reverseRay (M.read (S.vertex d))) k := by
  induction k with
  | zero =>
    exact (advance_zero (show ValidPos (reverseRay (M.read (S.vertex d))) from
      M.support (S.vertex d))).symm
  | succ k ih =>
    have no : ¬R.keep (S.forward (alongDarts S d k)) := P.middle (k+1) (by omega) lt
    have v : S.vertex (alongDarts S d (k+1)) =
        S.forward.symm (S.vertex (alongDarts S d k)) := by
      change S.forward (S.opposite (S.forward (alongDarts S d k))) =
        S.forward.symm (S.forward (S.opposite (alongDarts S d k)))
      rw [R.skip_step_reverse _ no,S.forward.symm_apply_apply]
    rw [v,M.backward_step,ih (by omega),advance_succ]

theorem MarkedRelativeMap.internal_cancel {D : Type} {S : DartPerms D} {R : Retains S}
    (M : MarkedRelativeMap S R) {d : D} {n : Nat} (P : ReturnInterval R d n)
    (i : Nat) (pos : 0 < i) (lt : i < n) :
    cancelsAt (M.read d) (M.read (S.vertex d)) i = true := by
  have e := M.cancel_at_removed _ (P.middle i pos lt)
  have l : turnPower (M.read d) i = turnPower (M.read (alongDarts S d i)) 0 := by
    rw [M.forward_read,turnPower_zero_advance]
  have r : turnPower (reverseRay (M.read (S.vertex d))) i =
      -turnPower (M.read (S.vertex (alongDarts S d i))) 0 := by
    rw [← turnPower_zero_advance,← M.other_read P i lt,turnPower_zero_reverse]
  unfold cancelsAt
  rw [l,r,sub_neg_eq_add]
  exact decide_eq_true e

theorem MarkedRelativeMap.face_bound {D : Type} {S : DartPerms D} {R : Retains S}
    (M : MarkedRelativeMap S R) {d : D} {n : Nat} (P : ReturnInterval R d n) :
    n ≤ faceSize (M.read d) := by
  by_contra bad
  have skip := P.middle (faceSize (M.read d)) (face_pos (M.read d)) (by omega)
  rw [M.face_period] at skip
  exact skip P.first

theorem MarkedRelativeMap.other_face_size {D : Type} {S : DartPerms D} {R : Retains S}
    (M : MarkedRelativeMap S R) {d : D} {n : Nat} (P : ReturnInterval R d n) :
    faceSize (M.read (reverseStart S d n)) = faceSize (M.read (S.vertex d)) := by
  have e := M.forward_read (reverseStart S d n) n
  rw [reversed_last P] at e
  exact (congrArg faceSize e).symm

theorem MarkedRelativeMap.interval_candidate {D : Type} {S : DartPerms D} {R : Retains S}
    (M : MarkedRelativeMap S R) {d : D} {n : Nat} (P : ReturnInterval R d n) :
    InteriorCandidate (M.read d) (M.read (S.vertex d)) n := by
  have b := M.face_bound P
  have q := M.face_bound (reversed_interval P)
  rw [M.other_face_size P] at q
  refine ⟨M.reduced_edge d,P.positive,Nat.le_min.mpr ⟨b,q⟩,?_⟩
  apply List.all_eq_true.mpr
  intro i hi
  obtain ⟨j,jlt,rfl⟩ := List.mem_range'.mp hi
  exact M.internal_cancel P _ (by omega) (by omega)

theorem MarkedRelativeMap.certified_interval {D : Type} {S : DartPerms D} {R : Retains S}
    (M : MarkedRelativeMap S R) {d : D} {n : Nat} (P : ReturnInterval R d n) :
    n < min (faceSize (M.read d)) (faceSize (M.read (S.vertex d))) ∧
      ∃ w, weightAt (M.read d) (M.read (S.vertex d)) n = some w ∧ w ≤ 6642 := by
  have a := M.factor_at d
  have b := M.factor_at (S.vertex d)
  rw [M.factor_same] at b
  have c := M.interval_candidate P
  generalize eq : M.vertex_factor d = f at a b
  fin_cases f
  · exact exact_candidate_ray0 _ _ _ (M.support _) (M.support _) a b c
  · exact exact_candidate_ray1 _ _ _ (M.support _) (M.support _) a b c

#print axioms MarkedRelativeMap.internal_cancel
#print axioms MarkedRelativeMap.interval_candidate
#print axioms MarkedRelativeMap.certified_interval
end AK3.SSeven.Curvature
