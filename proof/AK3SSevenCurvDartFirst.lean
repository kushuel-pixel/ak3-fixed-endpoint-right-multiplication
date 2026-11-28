import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Fintype.Perm
import AK3SSevenCurvDartInterval

namespace AK3.SSeven.Curvature

theorem alongDarts_perm {D : Type} (S : DartPerms D) (d : D) (n : ℕ) :
    alongDarts S d n = (S.forward^n) d := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [alongDarts_succ,ih,pow_succ']
    rfl

theorem alongDarts_inj {D : Type} (S : DartPerms D) (n : ℕ) :
    Function.Injective (fun d=>alongDarts S d n) := by
  intro a b H
  simp only [alongDarts_perm] at H
  exact (S.forward^n).injective H

theorem dart_period {D : Type} [Finite D] (S : DartPerms D) :
    ∃ n : ℕ, 0 < n ∧ ∀ d, alongDarts S d n=d := by
  classical
  let _ : Fintype D := Fintype.ofFinite D
  refine ⟨orderOf S.forward,orderOf_pos S.forward,?_⟩
  intro d
  rw [alongDarts_perm,pow_orderOf_eq_one]
  rfl

abbrev KeptDart {D : Type} {S : DartPerms D} (R : Retains S) := {d : D // R.keep d}

structure FirstReturns {D : Type} {S : DartPerms D} (R : Retains S) where
  len : KeptDart R→ℕ
  interval : ∀ d, ReturnInterval R d.val (len d)

theorem exists_return {D : Type} [Finite D] {S : DartPerms D} (R : Retains S) (d : KeptDart R) :
    ∃ n : ℕ, 0 < n ∧ R.keep (alongDarts S d.val n) := by
  obtain ⟨n,hn,P⟩ := dart_period S
  exact ⟨n,hn,(P d.val).symm ▸ d.property⟩

noncomputable def finiteFirstReturns {D : Type} [Finite D] {S : DartPerms D} (R : Retains S) :
    FirstReturns R := by
  classical
  let f := fun d => Nat.find (exists_return R d)
  refine ⟨f,?_⟩
  intro d
  obtain ⟨A,B⟩ := Nat.find_spec (exists_return R d)
  refine ⟨A,d.property,B,?_⟩
  intro i p q H
  exact (not_le.mpr q) (Nat.find_min' (exists_return R d) ⟨p,H⟩)

def FirstReturns.next {D : Type} {S : DartPerms D} {R : Retains S} (F : FirstReturns R)
    (d : KeptDart R) : KeptDart R :=
  ⟨alongDarts S d.val (F.len d),(F.interval d).last⟩

def FirstReturns.reverse {D : Type} {S : DartPerms D} {R : Retains S} (F : FirstReturns R)
    (d : KeptDart R) : KeptDart R :=
  ⟨reverseStart S d.val (F.len d),(reversed_interval (F.interval d)).first⟩

theorem FirstReturns.reverse_length {D : Type} {S : DartPerms D} {R : Retains S}
    (F : FirstReturns R) (d : KeptDart R) : F.len (F.reverse d)=F.len d :=
  first_return_unique (F.interval _) (reversed_interval (F.interval d))

theorem FirstReturns.reverse_invol {D : Type} {S : DartPerms D} {R : Retains S}
    (F : FirstReturns R) : Function.Involutive F.reverse := by
  intro d
  apply Subtype.ext
  change reverseStart S (reverseStart S d.val (F.len d)) (F.len (F.reverse d))=d.val
  rw [F.reverse_length,reverseStart_invol (F.interval d)]

theorem FirstReturns.next_reverse {D : Type} {S : DartPerms D} {R : Retains S}
    (F : FirstReturns R) (d : KeptDart R) :
    (F.next (F.reverse d)).val=S.vertex d.val := by
  change alongDarts S (reverseStart S d.val (F.len d)) (F.len (F.reverse d))=S.vertex d.val
  rw [F.reverse_length,reversed_last (F.interval d)]

theorem FirstReturns.reverse_ne {D : Type} {S : DartPerms D} {R : Retains S}
    (F : FirstReturns R) (d : KeptDart R) : F.reverse d≠d := by
  intro E
  have E' : reverseStart S d.val (F.len d)=d.val := congrArg Subtype.val E
  let n := F.len d
  have P : ReturnInterval R d.val n := F.interval d
  have hn := P.positive
  by_cases H : n%2=0
  · have h₁ : 0<n/2 := by omega
    have i_lt : n/2-1<n := by omega
    have h : n-1-(n/2-1)=n/2 := by omega
    have A := reversed_trace P (n/2-1) i_lt
    rw [show reverseStart S d.val n=d.val from E',h] at A
    have B : S.vertex (alongDarts S d.val (n/2))=alongDarts S d.val (n/2) := by
      rw [DartPerms.vertex,←A,←alongDarts_succ,show n/2-1+1=n/2 by omega]
    exact R.skip_ne _ (P.middle _ (by omega) (by omega)) B
  · have h : n-1-n/2=n/2 := by omega
    have A := reversed_trace P (n/2) (by omega)
    rw [show reverseStart S d.val n=d.val from E',h] at A
    exact S.opp_distinct _ A.symm

def FirstReturns.edgePerm {D : Type} {S : DartPerms D} {R : Retains S}
    (F : FirstReturns R) : Equiv.Perm (KeptDart R) :=
  ⟨F.reverse,F.reverse,F.reverse_invol,F.reverse_invol⟩

def Retains.vertexPerm {D : Type} {S : DartPerms D} (R : Retains S) : Equiv.Perm (KeptDart R) where
  toFun d := ⟨S.vertex d.val,(R.keep_vertex _).mpr d.property⟩
  invFun d := ⟨S.opposite (S.forward.symm d.val),by
    apply (R.keep_vertex _).mp
    unfold DartPerms.vertex
    rw [S.opp_invol,S.forward.apply_symm_apply]
    exact d.property⟩
  left_inv d := by
    apply Subtype.ext
    change S.opposite (S.forward.symm (S.forward (S.opposite d.val)))=d.val
    rw [S.forward.symm_apply_apply,S.opp_invol]
  right_inv d := by
    apply Subtype.ext
    change S.forward (S.opposite (S.opposite (S.forward.symm d.val)))=d.val
    rw [S.opp_invol,S.forward.apply_symm_apply]

theorem FirstReturns.next_eq {D : Type} {S : DartPerms D} {R : Retains S}
    (F : FirstReturns R) (d : KeptDart R) :
    F.next d=R.vertexPerm (F.reverse d) := by
  apply Subtype.ext
  have H := F.next_reverse (F.reverse d)
  rw [F.reverse_invol] at H
  exact H

def FirstReturns.facePerm {D : Type} {S : DartPerms D} {R : Retains S}
    (F : FirstReturns R) : Equiv.Perm (KeptDart R) :=
  F.edgePerm.trans R.vertexPerm

theorem FirstReturns.facePerm_next {D : Type} {S : DartPerms D} {R : Retains S}
    (F : FirstReturns R) (d : KeptDart R) : F.facePerm d=F.next d :=
  (F.next_eq d).symm

theorem FirstReturns.vertex_unchanged {D : Type} {S : DartPerms D} {R : Retains S}
    (F : FirstReturns R) (d : KeptDart R) : F.facePerm (F.edgePerm d)=R.vertexPerm d := by
  change R.vertexPerm (F.reverse (F.reverse d))=R.vertexPerm d
  rw [F.reverse_invol]

end AK3.SSeven.Curvature
