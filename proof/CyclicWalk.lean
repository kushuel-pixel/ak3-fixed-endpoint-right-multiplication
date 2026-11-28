import BaseFaceCount

namespace AK3.SSeven.FreeCap.BaseZero
open Equiv CapSchedule Scaffold BandOverlay BandDeletion SewnCount Surgery ScaffoldBands

theorem walk_first {a b : Node} {l : List Dart} (h : Walk a l b) (p : 0<l.length) :
    l[0].source=a := by
  cases h with
  | nil => simp at p
  | cons => rfl

theorem walk_nil_end {a b : Node} (h : Walk a [] b) : a=b := by
  cases h
  rfl

theorem walk_final {a b : Node} {l : List Dart} (h : Walk a l b)
    (j : Nat) (p : j<l.length) (hj : j+1=l.length) :
    l[j].target=b := by
  induction h generalizing j with
  | nil => simp at p
  | @cons d ds v h ih =>
    cases j with
    | zero =>
      have k : ds=[] := by
        apply List.length_eq_zero_iff.mp
        simp only [List.length_cons] at hj
        omega
      subst ds
      exact walk_nil_end h
    | succ j =>
      simp only [List.length_cons] at hj p
      exact ih j (by omega) (by omega)

theorem walk_neighbor {a b : Node} {l : List Dart} (h : Walk a l b)
    (j : Nat) (p : j+1<l.length) :
    (l[j]'(by omega)).target = l[j+1].source := by
  induction h generalizing j with
  | nil => simp at p
  | @cons d ds v h ih =>
    cases j with
    | zero =>
      simp only [List.length_cons] at p
      exact (walk_first h (by omega)).symm
    | succ j =>
      simp only [List.length_cons] at p
      exact ih j (by omega)

theorem walk_wrap {a : Node} {l : List Dart} (h : Walk a l a) (j : Nat) (p : j<l.length) :
    l[j].target = (l[(j+1)%l.length]'(Nat.mod_lt _ (by omega))).source := by
  by_cases e : j+1<l.length
  · simpa only [Nat.mod_eq_of_lt e] using walk_neighbor h j e
  · have eq : j+1=l.length := by omega
    simpa only [eq,Nat.mod_self] using
      (walk_final h j p eq).trans (walk_first h (by omega)).symm

theorem perimeter_index (ds : List Cell) (j : Boundary ds) :
    ((perimeter ds).formPerm j).val = (j.val+1) % (outer 0 ds).length := by
  have hi : j.val<(perimeter ds).length := by simp [perimeter]
  have e := List.formPerm_apply_getElem (perimeter ds) (List.nodup_finRange _) j.val hi
  simpa [perimeter] using congrArg Fin.val e

theorem rotate_index {m : Nat} (j : Fin m) :
    (finRotate m j).val=(j.val+1)%m := by
  have : NeZero m := j.neZero
  rw [finRotate_apply]
  change (j.val+1%m)%m=_
  exact Nat.add_mod_mod _ _ _

def originalDart (ds : List Cell) (x : Original ds) : Dart := (attachIndex ds x).val

theorem outer_next (ds : List Cell) (j : Boundary ds) :
    (originalDart ds (.inl ((perimeter ds).formPerm j))).source =
      (originalDart ds (.inl j)).target := by
  have h := walk_wrap (outer_walk 0 ds) j.val j.isLt
  let k : Boundary ds := ⟨(j.val+1)%(outer 0 ds).length,Nat.mod_lt _ (outer_pos ds)⟩
  have e : (perimeter ds).formPerm j=k := Fin.ext (perimeter_index ds j)
  rw [e]
  exact h.symm

theorem inner_next (ds : List Cell) (i : Place ds) :
    (originalDart ds (.inr (faceForward ds i))).source = (originalDart ds (.inr i)).target := by
  obtain ⟨f,j⟩ := i
  have m : (Blocks ds)[f.val]∈inner 0 ds := List.getElem_mem f.isLt
  obtain ⟨a,h⟩ := inner_walk 0 ds _ m
  have e := walk_wrap h j.val j.isLt
  let k : Slot f := ⟨(j.val+1)%((Blocks ds)[f.val]).length,Nat.mod_lt _ (face_nonempty f)⟩
  have eq : faceForward ds ⟨f,j⟩=⟨f,k⟩ :=
    congrArg (Sigma.mk f) (Fin.ext (rotate_index j))
  rw [eq]
  exact e.symm

#print axioms walk_wrap
#print axioms outer_next
#print axioms inner_next
end AK3.SSeven.FreeCap.BaseZero
