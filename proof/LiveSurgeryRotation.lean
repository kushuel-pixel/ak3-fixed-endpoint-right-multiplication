import LiveMinimum

namespace AK3.SSeven.FreeCap.LiveBoundary
open Equiv SewnCount Scaffold Surgery BandOverlay Seam CapSchedule Switch Dipole
open LiteralMirror ReducedPreparation

variable {ds : List Cell} {p : Perm (Augmented ds)} {es : BandList ds}
  {live : FaceId ds → Prop} {f g : FaceId ds}

noncomputable def liveAway (p : Perm (Augmented ds)) (f g : FaceId ds) :=
  p*(duel ds)⁻¹*awayRotation f g

theorem liveAway_other (j : Place ds) (h : keepRows f g j.1) :
    liveAway p f g (.inr j)=p (.inr j) := by
  change p ((duel ds)⁻¹ (awayRotation f g (.inr j)))=_
  have no (a : FaceId ds) (hne : j.1≠a) : (Sum.inr j : Augmented ds)∉clock a := by
    intro m
    obtain ⟨u,eq⟩ := (clock_mem a _).mp m
    exact hne (congrArg Sigma.fst (Sum.inr.inj eq))
  rw [away_rotation_unchanged f g _ (no f h.1) (no g h.2)]
  exact congrArg p ((duel ds).symm_apply_apply _)

theorem liveAway_fixes (s : Live ds p es live) (ne : f≠g) (lf : live f) (lg : live g)
    (d : Augmented ds) (h : d∈clock f ∨ d∈clock g) : liveAway p f g d=d := by
  have atRow (a : FaceId ds) (ha : live a) (m : d∈clock a) :
      p ((duel ds)⁻¹ d)=d := by
    obtain ⟨u,eq⟩ := (clock_mem a _).mp m
    rw [eq]
    let j := (faceForward ds)⁻¹ (⟨a,u⟩ : Place ds)
    have nxt : faceForward ds j=⟨a,u⟩ := (faceForward ds).apply_symm_apply _
    have row : j.1=a := by
      have h := power_row j 1
      rw [pow_one,nxt] at h
      exact h
    have inv : (duel ds)⁻¹ (.inr ⟨a,u⟩) = .inr j := by
      apply (duel ds).injective
      rw [overlay_inner,nxt]
      exact (duel ds).apply_symm_apply _
    rw [inv,s.step j (row.symm ▸ ha),nxt]
  change p ((duel ds)⁻¹ (awayRotation f g d))=d
  rw [away_fixes ne d h]
  exact h.elim (atRow f lf) (atRow g lg)

theorem live_surgical_rotation (u : Slot f) (v : Slot g) :
    beforeSurgery (liveAway p f g) (afterCut (clock f) u.val) (afterCut (clock g) v.val)
      (.inr ⟨f,u⟩) (.inr ⟨g,v⟩)=p := by
  unfold beforeSurgery liveAway awayRotation
  rw [clock_cut_form,clock_cut_form]
  simp [mul_assoc]

theorem live_pow (s : Live ds p es live) (i : Place ds) (li : live i.1) (n : Nat) :
    (p^n) (.inr i)=.inr ((faceForward ds ^ n) i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',pow_succ',Perm.mul_apply,Perm.mul_apply,ih,s.step _ (power_row i n ▸ li)]

theorem live_distinct_cycles (s : Live ds p es live) (ne : f≠g) (lf : live f)
    (u : Slot f) (v : Slot g) :
    ¬p.SameCycle (.inr ⟨f,u⟩) (.inr ⟨g,v⟩) := by
  intro h
  obtain ⟨n,_,hn⟩ := h.exists_pow_eq'
  rw [live_pow s ⟨f,u⟩ lf n] at hn
  exact ne ((power_row (⟨f,u⟩ : Place ds) n).trans (congrArg Sigma.fst (Sum.inr.inj hn)))

#print axioms liveAway_fixes
#print axioms live_surgical_rotation
#print axioms live_distinct_cycles
end AK3.SSeven.FreeCap.LiveBoundary
