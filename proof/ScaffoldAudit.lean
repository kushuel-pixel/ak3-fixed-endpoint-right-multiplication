import ScaffoldAttach

namespace AK3.SSeven.FreeCap.Scaffold

theorem key_inj_on {ds : List Dart} (h : (ds.map Dart.key).Nodup) :
    ∀ a ∈ ds, ∀ b ∈ ds, a.key=b.key → a=b := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    obtain ⟨no,hn⟩ := List.nodup_cons.mp h
    intro a ha b hb e
    rcases List.mem_cons.mp ha with rfl|hasTail
    · rcases List.mem_cons.mp hb with rfl|hbsTail
      · rfl
      · exact False.elim (no (e ▸ List.mem_map_of_mem hbsTail))
    · rcases List.mem_cons.mp hb with rfl|hbsTail
      · have hm : a.key ∈ ds.map Dart.key := List.mem_map_of_mem hasTail
        exact False.elim (no (e ▸ hm))
      · exact ih hn a hasTail b hbsTail e

theorem dart_nodup (i : Nat) (ds : List Cell) : (allDarts i ds).Nodup := by
  apply (allDarts_perm i ds).nodup_iff.mpr
  have h := (List.nodup_iff_pairwise_ne.mp (core_keys i ds))
  rw [List.pairwise_map] at h
  rw [List.nodup_append]
  refine ⟨List.nodup_iff_pairwise_ne.mpr (h.imp (fun hn eq => hn (congrArg Dart.key eq))),
    ?_,?_⟩
  · rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply h.imp
    intro a b hn eq
    have k : a.flip.key=b.flip.key := congrArg Dart.key eq
    exact hn k
  · intro d hd b hb he
    obtain ⟨e,hm,rfl⟩ := List.mem_map.mp hb
    have hk : d.key = e.flip.key := congrArg Dart.key he
    have eq := key_inj_on (core_keys i ds) d hd e hm hk
    exact opposite_distinct e (he.symm.trans eq)

theorem base_face_nonempty (s : Face) : face s ≠ [] := by
  cases s with
  | none => decide +kernel
  | some s => fin_cases s <;> decide +kernel

theorem signed_face_nonempty (d : Cell) : signed d ≠ [] := by
  have h : 0 < (face d.kind).length := List.length_pos_iff.mpr (base_face_nonempty d.kind)
  have g : (signed d).length = (face d.kind).length := by
    cases hd : d.sign <;> simp [signed,hd,FreeGroup.invRev_length]
  exact List.length_pos_iff.mp (by omega)

theorem inner_nonempty (i : Nat) (ds : List Cell) :
    ∀ f ∈ inner i ds, f ≠ [] := by
  induction ds generalizing i with
  | nil => simp [inner]
  | cons d ds ih =>
    intro f h
    rcases List.mem_cons.mp h with rfl | h
    · have nh := signed_face_nonempty d
      intro he
      have eq := congrArg letters he
      simp only [letters_back,rim,chain_letters] at eq
      have e := congrArg List.length eq
      simp only [FreeGroup.invRev_length] at e
      exact nh (List.length_eq_zero_iff.mp e)
    · exact ih (i+1) f h

#print axioms dart_nodup
#print axioms inner_nonempty
end AK3.SSeven.FreeCap.Scaffold
