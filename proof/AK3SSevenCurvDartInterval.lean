import AK3SSevenCurvDartPerms

namespace AK3.SSeven.Curvature

def alongDarts {D : Type} (S : DartPerms D) (d : D) : ℕ→D
  | 0 => d
  | n+1 => S.forward (alongDarts S d n)

@[simp] theorem alongDarts_zero {D : Type} (S : DartPerms D) (d : D) :
    alongDarts S d 0=d := rfl
theorem alongDarts_succ {D : Type} (S : DartPerms D) (d : D) (n : ℕ) :
    alongDarts S d (n+1)=S.forward (alongDarts S d n) := rfl

theorem alongDarts_append {D : Type} (S : DartPerms D) (d : D) (k n : ℕ) :
    alongDarts S d (k+n)=alongDarts S (alongDarts S d k) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ,alongDarts_succ,alongDarts_succ,ih]

structure ReturnInterval {D : Type} {S : DartPerms D} (R : Retains S) (d : D) (n : ℕ) : Prop where
  positive : 0<n
  first : R.keep d
  last : R.keep (alongDarts S d n)
  middle : ∀ i, 0 < i → i < n → ¬R.keep (alongDarts S d i)

def reverseStart {D : Type} (S : DartPerms D) (d : D) (n : ℕ) : D :=
  S.opposite (alongDarts S d (n-1))

theorem opposite_keep_iff {D : Type} {S : DartPerms D} (R : Retains S) (d : D) :
    R.keep (S.opposite d)↔R.keep (S.forward d) := by
  have H := R.keep_vertex (S.opposite d)
  unfold DartPerms.vertex at H
  rw [S.opp_invol] at H
  exact H.symm

theorem reversed_trace {D : Type} {S : DartPerms D} {R : Retains S} {d : D} {n : ℕ}
    (P : ReturnInterval R d n) (i : ℕ) (H : i < n) :
    alongDarts S (reverseStart S d n) i = S.opposite (alongDarts S d (n-1-i)) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have U : n-1-i=(n-1-(i+1))+1 := by omega
    have Q : ¬R.keep (S.forward (alongDarts S d (n-1-(i+1)))) := by
      rw [←alongDarts_succ,←U]
      exact P.middle (n-1-i) (by omega) (by omega)
    rw [alongDarts_succ,ih (by omega),U,alongDarts_succ]
    exact R.skip_step_reverse _ Q

theorem reversed_last {D : Type} {S : DartPerms D} {R : Retains S} {d : D} {n : ℕ}
    (P : ReturnInterval R d n) :
    alongDarts S (reverseStart S d n) n=S.vertex d := by
  have L := P.positive
  conv_lhs => arg 3; rw [show n=(n-1)+1 by omega]
  rw [alongDarts_succ]
  have H := reversed_trace P (n-1) (by omega)
  have E : n-1-(n-1)=0 := by omega
  rw [E,alongDarts_zero] at H
  have X := congrArg S.forward H
  change S.forward (alongDarts S (reverseStart S d n) (n-1))=S.vertex d at X
  exact X

theorem reversed_interval {D : Type} {S : DartPerms D} {R : Retains S} {d : D} {n : ℕ}
    (P : ReturnInterval R d n) : ReturnInterval R (reverseStart S d n) n := by
  have V := P.positive
  refine ⟨V,?_,?_,?_⟩
  · apply (opposite_keep_iff R _).mpr
    rw [←alongDarts_succ,show n-1+1=n by omega]
    exact P.last
  · rw [reversed_last P]
    exact (R.keep_vertex d).mpr P.first
  · intro i p q T
    rw [reversed_trace P i q] at T
    have T' := (opposite_keep_iff R _).mp T
    rw [←alongDarts_succ] at T'
    exact P.middle _ (by omega) (by omega) T'

theorem reverseStart_invol {D : Type} {S : DartPerms D} {R : Retains S} {d : D} {n : ℕ}
    (P : ReturnInterval R d n) :
    reverseStart S (reverseStart S d n) n=d := by
  have v := P.positive
  change S.opposite (alongDarts S (reverseStart S d n) (n-1))=d
  rw [reversed_trace P (n-1) (by omega),Nat.sub_self,alongDarts_zero,S.opp_invol]

theorem first_return_unique {D : Type} {S : DartPerms D} {R : Retains S} {d : D} {m n : ℕ}
    (P : ReturnInterval R d m) (Q : ReturnInterval R d n) : m=n := by
  rcases lt_trichotomy m n with H|H|H
  · exact False.elim (Q.middle m P.positive H P.last)
  · exact H
  · exact False.elim (P.middle n Q.positive H Q.last)

end AK3.SSeven.Curvature
