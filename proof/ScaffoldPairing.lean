import ScaffoldFaces

namespace AK3.SSeven.FreeCap.Scaffold

def allDarts (i : Nat) (ds : List Cell) := outer i ds ++ (inner i ds).flatten

theorem perm_swap {α : Type} (a b c : List α) :
    (a ++ b ++ c).Perm (b ++ a ++ c) :=
  List.perm_append_comm.append_right c

theorem perm_exchange {α : Type} (a b c d : List α) :
    (a ++ b ++ c ++ d).Perm (a ++ c ++ b ++ d) := by
  simpa only [List.append_assoc] using (perm_swap b c d).append_left a

theorem back_perm (d : List Dart) : (back d).Perm (d.map Dart.flip) :=
  (List.reverse_perm d).map _

theorem allDarts_perm (i : Nat) (ds : List Cell) :
    (allDarts i ds).Perm (core i ds ++ (core i ds).map Dart.flip) := by
  induction ds generalizing i with
  | nil => rfl
  | cons d ds ih =>
    let A := arm i d
    let B := rim i d
    let X := outer (i+1) ds
    let Y := (inner (i+1) ds).flatten
    let K := core (i+1) ds
    have m := ih (i+1)
    change (A ++ B ++ back A ++ X ++ (back B ++ Y)).Perm
      ((A ++ B ++ K) ++ ((A ++ B ++ K).map Dart.flip))
    have p1 : (A ++ B ++ back A ++ X ++ (back B ++ Y)).Perm
        (A ++ B ++ back A ++ back B ++ X ++ Y) := by
      simpa only [List.append_assoc] using (perm_exchange (A++B++back A) X (back B) Y)
    have p2 : (A ++ B ++ back A ++ back B ++ X ++ Y).Perm
        (A ++ B ++ A.map Dart.flip ++ B.map Dart.flip ++ K ++ K.map Dart.flip) := by
      have q := ((back_perm A).append (back_perm B)).append m
      simpa only [allDarts,List.append_assoc] using q.append_left (A++B)
    have p3 : (A ++ B ++ A.map Dart.flip ++ B.map Dart.flip ++ K ++ K.map Dart.flip).Perm
        ((A ++ B ++ K) ++ ((A ++ B ++ K).map Dart.flip)) := by
      simpa only [List.map_append,List.append_assoc] using
        (perm_exchange (A++B) (A.map Dart.flip ++ B.map Dart.flip) K (K.map Dart.flip))
    exact p1.trans (p2.trans p3)

def ownerAtLeast (i : Nat) : Kind → Prop
  | .stem k => i≤k
  | .face k => i≤k
  | .exceptional => True

theorem chain_kind {d : Dart} {k : Kind} {j : Nat} {v : Nat → Node} {w : Word}
    (h : d ∈ chain k j v w) : d.key.1=k := by
  have m : d.key ∈ (chain k j v w).map Dart.key := List.mem_map_of_mem h
  rw [chain_key] at m
  obtain ⟨_,_,e⟩ := List.mem_map.mp m
  exact (congrArg Prod.fst e).symm

theorem core_from (i : Nat) (ds : List Cell) :
    ∀ d ∈ core i ds, ownerAtLeast i d.key.1 := by
  induction ds generalizing i with
  | nil =>
    intro d h
    rcases List.mem_singleton.mp h with rfl
    trivial
  | cons c ds ih =>
    intro d h
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · have e : d.key.1 = .stem i := chain_kind h
        simp [e,ownerAtLeast]
      · have e : d.key.1 = .face i := chain_kind h
        simp [e,ownerAtLeast]
    · have m := ih (i+1) d h
      cases e : d.key.1 <;> simp [e,ownerAtLeast] at m ⊢ <;> omega

theorem chain_key_nodup (k : Kind) (j : Nat) (v : Nat → Node) (w : Word) :
    ((chain k j v w).map Dart.key).Nodup := by
  rw [chain_key,List.nodup_iff_pairwise_ne,List.pairwise_map]
  exact (List.nodup_iff_pairwise_ne.mp List.nodup_range').imp (fun f e => f (congrArg Prod.snd e))

theorem no_cross_keys {a b : List Dart}
    (ha : (a.map Dart.key).Nodup) (hb : (b.map Dart.key).Nodup)
    (sep : ∀ d ∈ a, ∀ e ∈ b, d.key ≠ e.key) : ((a++b).map Dart.key).Nodup := by
  rw [List.map_append,List.nodup_append]
  refine ⟨ha,hb,?_⟩
  intro k kA l lB
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp kA
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp lB
  exact sep d hd e he

theorem core_keys (i : Nat) (ds : List Cell) : ((core i ds).map Dart.key).Nodup := by
  induction ds generalizing i with
  | nil => simp [core]
  | cons c ds ih =>
    change ((arm i c ++ rim i c ++ core (i+1) ds).map Dart.key).Nodup
    refine no_cross_keys ?_ (ih (i+1)) ?_
    · apply no_cross_keys (chain_key_nodup ..) (chain_key_nodup ..)
      intro d hd e he eq
      have dK : d.key.1 = .stem i := chain_kind hd
      have eK : e.key.1 = .face i := chain_kind he
      have hh := congrArg Prod.fst eq
      rw [dK,eK] at hh
      contradiction
    · intro d hd e he eq
      have h := core_from (i+1) ds e he
      rw [←eq] at h
      rcases List.mem_append.mp hd with hd | hd
      · have dK : d.key.1 = .stem i := chain_kind hd
        simp [dK,ownerAtLeast] at h
      · have dK : d.key.1 = .face i := chain_kind hd
        simp [dK,ownerAtLeast] at h

theorem opposite_present (i : Nat) (ds : List Cell) {d : Dart}
    (h : d ∈ allDarts i ds) : d.flip ∈ allDarts i ds := by
  rw [(allDarts_perm i ds).mem_iff,List.mem_append] at h ⊢
  rcases h with h | h
  · exact Or.inr (List.mem_map_of_mem h)
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
    exact Or.inl (by simpa only [e.flip_flip] using he)

theorem opposite_distinct (d : Dart) : d.flip ≠ d := by
  intro h
  have e := congrArg (fun d : Dart => d.letter.2) h
  change (!d.letter.2) = d.letter.2 at e
  cases he : d.letter.2 <;> simp [he] at e

#print axioms allDarts_perm
#print axioms core_keys
#print axioms opposite_present
end AK3.SSeven.FreeCap.Scaffold
