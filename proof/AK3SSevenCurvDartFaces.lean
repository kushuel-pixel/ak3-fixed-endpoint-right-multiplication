import AK3SSevenCurvDartPartition

namespace AK3.SSeven.Curvature

def FirstReturns.compressed {D : Type} {S : DartPerms D} {R : Retains S}
    (F : FirstReturns R) : DartPerms (KeptDart R) where
  opposite := F.edgePerm
  forward := F.facePerm
  opp_invol := F.reverse_invol
  opp_distinct := F.reverse_ne

theorem FirstReturns.compressed_vertex {D : Type} {S : DartPerms D} {R : Retains S}
    (F : FirstReturns R) (a : KeptDart R) :
    F.compressed.vertex a=R.vertexPerm a :=
  F.vertex_unchanged a

private theorem expand_face_steps {D : Type} {S : DartPerms D} {R : Retains S}
    (F : FirstReturns R) (a : KeptDart R) (n : ℕ) :
    ∃ k, alongDarts S a.val k=(alongDarts F.compressed a n).val := by
  induction n with
  | zero => exact ⟨0,rfl⟩
  | succ n ih =>
    obtain ⟨k,H⟩ := ih
    let b := alongDarts F.compressed a n
    refine ⟨k+F.len b,?_⟩
    change alongDarts S a.val k=b.val at H
    rw [alongDarts_append,H,alongDarts_succ]
    change alongDarts S b.val (F.len b)=(F.facePerm b).val
    rw [F.facePerm_next]
    rfl

private theorem contract_face_steps {D : Type} {S : DartPerms D} {R : Retains S}
    (F : FirstReturns R) (a b : KeptDart R) (n : ℕ) (E : alongDarts S a.val n=b.val) :
    ∃ k, alongDarts F.compressed a k=b := by
  induction n using Nat.strong_induction_on generalizing a with
  | h n ih =>
    by_cases N : n=0
    · subst n
      exact ⟨0,Subtype.ext E⟩
    · have p : 0 < n := Nat.pos_of_ne_zero N
      have d : F.len a ≤ n := by
        by_contra v
        exact (F.interval a).middle n p (by omega) (E.symm ▸ b.property)
      have pp := (F.interval a).positive
      have G : alongDarts S (F.next a).val (n-F.len a)=b.val := by
        change alongDarts S (alongDarts S a.val (F.len a)) (n-F.len a)=b.val
        rw [←alongDarts_append,Nat.add_sub_of_le d]
        exact E
      obtain ⟨k,T⟩ := ih (n-F.len a) (by omega) (F.next a) G
      refine ⟨k+1,?_⟩
      rw [←alongDarts_from_next]
      change alongDarts F.compressed (F.facePerm a) k=b
      simpa only [F.facePerm_next] using T

/-- On retained darts, the compressed and original oriented face orbits
coincide. The same finite dart model also proves every face has a retained
representative, so no new face is created and none discarded. -/
theorem FirstReturns.same_face {D : Type} {S : DartPerms D} {R : Retains S}
    (F : FirstReturns R) (a b : KeptDart R) :
    (∃ n, alongDarts F.compressed a n=b) ↔ (∃ n, alongDarts S a.val n=b.val) := by
  constructor
  · rintro ⟨n,h⟩
    obtain ⟨k,E⟩ := expand_face_steps F a n
    exact ⟨k,h ▸ E⟩
  · rintro ⟨n,h⟩
    exact contract_face_steps F a b n h

end AK3.SSeven.Curvature
