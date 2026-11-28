import AnchoredComponent

namespace AK3.SSeven.FreeCap.Anchored
open Equiv SewnCount Vertex Scaffold SlotPrune

/-- The coefficient-side identifications on actual sewn face slots.
Each coefficient side joins its preceding and following corner, and
its mate identifies the two incidences of the same edge. -/
inductive CoeffLink {ds : List Cell} {ps : Edges}
    (h : ReductionCap (tape ds ++ [C]) ps) : Place ds → Place ds → Prop
  | along (p) (non : ¬ stable p) : CoeffLink h p (faceForward ds p)
  | mate (p) (non : ¬ stable p) : CoeffLink h p (opposite h p)

abbrev CoeffRegion {ds : List Cell} {ps : Edges}
    (h : ReductionCap (tape ds ++ [C]) ps) :=
  Relation.EqvGen (CoeffLink h)

theorem interval_in_region {ds : List Cell} {ps : Edges}
    (h : ReductionCap (tape ds ++ [C]) ps) (p : Place ds) (n : Nat)
    (non : ∀ i < n, ¬ stable ((faceForward ds ^ i) p)) :
    CoeffRegion h p ((faceForward ds ^ n) p) := by
  induction n with
  | zero => simpa using (Relation.EqvGen.refl p : CoeffRegion h p p)
  | succ n ih =>
    rw [pow_succ',Perm.mul_apply]
    exact .trans _ _ _ (ih (fun i hi => non i (by omega)))
      (.rel _ _ (.along _ (non n (by omega))))

/-- Even a coefficient occurrence belongs to a gap with a literal
stable endpoint whenever its original face has any stable side. -/
theorem literal_gap_right_endpoint {ds : List Cell} {ps : Edges}
    (h : ReductionCap (tape ds ++ [C]) ps) (p : Place ds)
    (hit : ∃ q : Place ds, p.1=q.1 ∧ stable q) :
    ∃ n : Nat, stable ((faceForward ds ^ n) p) ∧
      (∀ i < n, ¬ stable ((faceForward ds ^ i) p)) ∧
      CoeffRegion h p ((faceForward ds ^ n) p) := by
  classical
  have ex : ∃ n : Nat, stable ((faceForward ds ^ n) p) := by
    obtain ⟨q,hq,st⟩ := hit
    obtain ⟨m,_,hm⟩ := ((same_face p q).mpr hq).exists_pow_eq'
    exact ⟨m,hm.symm ▸ st⟩
  have no (i : Nat) (hi : i < Nat.find ex) : ¬ stable ((faceForward ds ^ i) p) := by
    intro c
    exact (Nat.not_le_of_lt hi) (Nat.find_min' ex c)
  exact ⟨Nat.find ex,Nat.find_spec ex,no,interval_in_region h p _ no⟩

/-- The coefficient-only faces, including the exterior one-letter face,
are each contained in a single region, not split between charges. -/
theorem unhit_face_one_region {ds : List Cell} {ps : Edges}
    (h : ReductionCap (tape ds ++ [C]) ps) (p q : Place ds)
    (face : p.1=q.1) (empty : ∀ i : Slot p.1, ¬ stable ⟨p.1,i⟩) :
    CoeffRegion h p q := by
  obtain ⟨n,_,hn⟩ := ((same_face p q).mpr face).exists_pow_eq'
  rw [←hn]
  apply interval_in_region
  intro i _
  have f : p.1=((faceForward ds ^ i) p).1 := by
    apply (same_face _ _).mp
    exact ⟨i,by rw [zpow_natCast]⟩
  generalize (faceForward ds ^ i) p = w at f ⊢
  rcases p with ⟨a,j⟩
  rcases w with ⟨b,k⟩
  change a=b at f
  subst b
  exact empty k

#print axioms literal_gap_right_endpoint
#print axioms unhit_face_one_region
end AK3.SSeven.FreeCap.Anchored
