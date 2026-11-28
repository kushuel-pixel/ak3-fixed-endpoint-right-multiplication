import AK3SSevenCurvMass

namespace AK3.SSeven.Curvature

/-- Darts are oriented face-edge occurrences. Opposite exchanges the two
edge occurrences; forward keeps the oriented face. -/
structure DartPerms (D : Type) where
  opposite : Equiv.Perm D
  forward : Equiv.Perm D
  opp_invol : Function.Involutive opposite
  opp_distinct : ∀ d, opposite d≠d

def DartPerms.vertex {D : Type} (S : DartPerms D) (d : D) : D :=
  S.forward (S.opposite d)

theorem DartPerms.vertex_inj {D : Type} (S : DartPerms D) : Function.Injective S.vertex :=
  S.forward.injective.comp S.opposite.injective

/-- Sufficient connectedness, expressed directly as no closed nonempty
collection of darts except the whole map. -/
def DartPerms.Connected {D : Type} (S : DartPerms D) : Prop :=
  ∀ P : D→Prop, (∃ d,P d) →
    (∀ d,P d→P (S.opposite d)) → (∀ d,P d→P (S.forward d)) → ∀ d,P d

structure Retains {D : Type} (S : DartPerms D) where
  keep : D→Prop
  keep_vertex : ∀ d, keep (S.vertex d)↔keep d
  skip_two : ∀ d, ¬keep d → S.vertex (S.vertex d)=d
  skip_ne : ∀ d, ¬keep d → S.vertex d≠d

theorem Retains.skip_backward {D : Type} {S : DartPerms D} (R : Retains S)
    (d : D) (h : ¬R.keep d) :
    S.forward (S.opposite d)=S.opposite (S.forward.symm d) := by
  apply S.vertex_inj
  change S.vertex (S.vertex d)=S.forward (S.opposite (S.opposite (S.forward.symm d)))
  rw [R.skip_two d h,S.opp_invol,S.forward.apply_symm_apply]

theorem Retains.skip_step_reverse {D : Type} {S : DartPerms D} (R : Retains S)
    (d : D) (h : ¬R.keep (S.forward d)) :
    S.forward (S.opposite (S.forward d))=S.opposite d := by
  rw [R.skip_backward _ h,S.forward.symm_apply_apply]

/-- No original face can be entirely suppressed. The exceptional dart
supplies a retained point; the proof also works with any retained point. -/
theorem face_meets_keep {D : Type} {S : DartPerms D} (R : Retains S)
    (Conn : S.Connected) (K : ∃ d,R.keep d)
    (P : D→Prop) (inh : ∃ d,P d) (F : ∀ d,P d→P (S.forward d))
    (B : ∀ d,P d→P (S.forward.symm d)) : ∃ d,P d ∧ R.keep d := by
  classical
  by_contra N
  have skip (d : D) (h : P d) : ¬R.keep d := fun r=>N ⟨d,h,r⟩
  let A : D→Prop := fun d=>P d ∨ P (S.opposite d)
  have AH : ∃ d,A d := by
    obtain ⟨d,h⟩ := inh
    exact ⟨d,Or.inl h⟩
  have AO (d : D) (h : A d) : A (S.opposite d) := by
    change P d ∨ P (S.opposite d) at h
    change P (S.opposite d) ∨ P (S.opposite (S.opposite d))
    rw [S.opp_invol]
    exact h.symm
  have AF (d : D) (h : A d) : A (S.forward d) := by
    change P d ∨ P (S.opposite d) at h
    rcases h with h|h
    · exact Or.inl (F d h)
    · have H := R.skip_backward (S.opposite d) (skip _ h)
      rw [S.opp_invol] at H
      right
      rw [H,S.opp_invol]
      exact B _ h
  obtain ⟨d,hd⟩ := K
  rcases Conn A AH AO AF d with h|h
  · exact skip d h hd
  · exact skip _ (F _ h) ((R.keep_vertex d).mpr hd)

end AK3.SSeven.Curvature
