import LiteralPairing

namespace AK3.SSeven.FreeCap.LiteralMirror
open Equiv SewnCount Scaffold Surgery BandOverlay Seam CapSchedule Switch Dipole

noncomputable def awayRotation {ds : List Cell} (f g : FaceId ds) : Perm (Augmented ds) :=
  duel ds * ((clock f).formPerm * (clock g).formPerm)⁻¹

theorem clocks_agree {ds : List Cell} {f g : FaceId ds} (ne : f≠g)
    (d : Augmented ds) (hit : d∈clock f ∨ d∈clock g) :
    ((clock f).formPerm*(clock g).formPerm) d=duel ds d := by
  rcases hit with hf|hg
  · have miss := clock_disjoint ne d hf
    obtain ⟨j,rfl⟩ := (clock_mem f d).mp hf
    rw [Perm.mul_apply,List.formPerm_apply_of_notMem miss,clock_step]
  · have m : (clock g).formPerm d∈clock g := List.formPerm_apply_mem_of_mem hg
    rw [Perm.mul_apply,List.formPerm_apply_of_notMem (clock_disjoint (Ne.symm ne) _ m)]
    obtain ⟨j,rfl⟩ := (clock_mem g d).mp hg
    exact clock_step _ _

theorem away_fixes {ds : List Cell} {f g : FaceId ds} (ne : f≠g)
    (d : Augmented ds) (hit : d∈clock f ∨ d∈clock g) :
    awayRotation f g d=d := by
  let q := (clock f).formPerm*(clock g).formPerm
  have h := clocks_agree ne d hit
  change q d = duel ds d at h
  have hb : q⁻¹ d∈clock f ∨ q⁻¹ d∈clock g := by
    have kept (x : Augmented ds) (h : x∈clock f ∨ x∈clock g) :
        q x∈clock f ∨ q x∈clock g := by
      rcases h with hf|hg
      · left
        change (clock f).formPerm ((clock g).formPerm x)∈clock f
        rw [List.formPerm_apply_of_notMem (clock_disjoint ne _ hf)]
        exact List.formPerm_apply_mem_of_mem hf
      · right
        have m := List.formPerm_apply_mem_of_mem hg
        change (clock f).formPerm ((clock g).formPerm x)∈clock g
        rw [List.formPerm_apply_of_notMem (clock_disjoint (Ne.symm ne) _ m)]
        exact m
    have n : q.SameCycle d (q⁻¹ d) := ⟨(-1 : ℤ),by simp⟩
    obtain ⟨k,_,e⟩ := n.exists_pow_eq'
    have stay (k : Nat) : (q^k) d∈clock f ∨ (q^k) d∈clock g := by
      induction k with
      | zero => simpa using hit
      | succ k ih => rw [pow_succ',Perm.mul_apply]; exact kept _ ih
    rw [←e]
    exact stay k
  have e := clocks_agree ne _ hb
  change q (q⁻¹ d)=duel ds (q⁻¹ d) at e
  change duel ds (q⁻¹ d)=d
  simpa using e.symm

theorem surgical_rotation_eq {ds : List Cell} (f g : FaceId ds) (u : Slot f) (v : Slot g) :
    beforeSurgery (awayRotation f g) (afterCut (clock f) u.val) (afterCut (clock g) v.val)
      (.inr ⟨f,u⟩) (.inr ⟨g,v⟩) = duel ds := by
  unfold beforeSurgery awayRotation
  rw [clock_cut_form,clock_cut_form]
  simp [mul_assoc]

theorem distinct_actual_cycles {ds : List Cell} {f g : FaceId ds}
    (ne : f≠g) (u : Slot f) (v : Slot g) :
    ¬ (duel ds).SameCycle (.inr ⟨f,u⟩) (.inr ⟨g,v⟩) := by
  intro h
  exact ne ((same_face _ _).mp ((inner_cycles _ _ _ _).mp h))

#print axioms away_fixes
#print axioms surgical_rotation_eq
end AK3.SSeven.FreeCap.LiteralMirror
