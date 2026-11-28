import AK3SSevenCurvDartFirst

namespace AK3.SSeven.Curvature

theorem alongDarts_from_next {D : Type} (S : DartPerms D) (d : D) (n : ℕ) :
    alongDarts S (S.forward d) n=alongDarts S d (n+1) := by
  rw [Nat.add_comm n 1,alongDarts_append]
  rfl

theorem kept_precedes {D : Type} [Finite D] {S : DartPerms D} (R : Retains S)
    (C : S.Connected) (K : ∃ a,R.keep a) (d : D) :
    ∃ n : ℕ, ∃ a : KeptDart R, alongDarts S a.val n=d := by
  let P : D→Prop := fun e=>∃ j : ℕ, alongDarts S e j=d
  have PF (e : D) (p : P e) : P (S.forward e) := by
    obtain ⟨j,h⟩ := p
    cases j with
    | zero =>
      obtain ⟨n,A,B⟩ := dart_period S
      exact ⟨n-1,by rw [alongDarts_from_next,show n-1+1=n by omega,B]; exact h⟩
    | succ j =>
      exact ⟨j,by rw [alongDarts_from_next]; exact h⟩
  have PB (e : D) (p : P e) : P (S.forward.symm e) := by
    obtain ⟨j,h⟩ := p
    exact ⟨j+1,by rw [←alongDarts_from_next,S.forward.apply_symm_apply]; exact h⟩
  obtain ⟨e,⟨n,h⟩,p⟩ := face_meets_keep R C K P ⟨d,0,rfl⟩ PF PB
  exact ⟨n,⟨e,p⟩,h⟩

abbrev IntervalPosition {D : Type} {S : DartPerms D} {R : Retains S} (F : FirstReturns R) :=
  Σ a : KeptDart R, Fin (F.len a)

def FirstReturns.spread {D : Type} {S : DartPerms D} {R : Retains S} (F : FirstReturns R)
    (p : IntervalPosition F) : D :=
  alongDarts S p.1.val p.2.val

theorem FirstReturns.spread_surj {D : Type} [Finite D] {S : DartPerms D} {R : Retains S}
    (F : FirstReturns R) (C : S.Connected) (K : ∃ a,R.keep a) : Function.Surjective F.spread := by
  classical
  intro d
  have E := kept_precedes R C K d
  let L := Nat.find E
  obtain ⟨a,H⟩ := Nat.find_spec E
  have H' : alongDarts S a.val L=d := H
  have T : L < F.len a := by
    by_contra u
    have B : F.len a≤L := by omega
    have P := (F.interval a).positive
    have N : alongDarts S (F.next a).val (L-F.len a)=d := by
      change alongDarts S (alongDarts S a.val (F.len a)) (L-F.len a)=d
      rw [←alongDarts_append,Nat.add_sub_of_le B]
      exact H'
    have q : L≤L-F.len a := Nat.find_min' E ⟨F.next a,N⟩
    omega
  exact ⟨⟨a,⟨L,T⟩⟩,H⟩

private theorem spread_offset {D : Type} {S : DartPerms D} {R : Retains S}
    (F : FirstReturns R) (a b : KeptDart R) (i : ℕ) (j : Fin (F.len b))
    (H : alongDarts S a.val i=alongDarts S b.val j.val) :
    j.val ≤ i := by
  by_contra g
  have E : j.val-i+i=j.val := by omega
  have B : a.val=alongDarts S b.val (j.val-i) := by
    apply alongDarts_inj S i
    change alongDarts S a.val i=alongDarts S (alongDarts S b.val (j.val-i)) i
    rwa [←alongDarts_append,E]
  have f := j.isLt
  exact (F.interval b).middle (j.val-i) (by omega) (by omega) (B ▸ a.property)

theorem FirstReturns.spread_inj {D : Type} {S : DartPerms D} {R : Retains S}
    (F : FirstReturns R) : Function.Injective F.spread := by
  rintro ⟨a,i⟩ ⟨b,j⟩ H
  change alongDarts S a.val i.val=alongDarts S b.val j.val at H
  have E : i.val=j.val := le_antisymm (spread_offset F b a j.val i H.symm)
    (spread_offset F a b i.val j H)
  have C : a=b := Subtype.ext (alongDarts_inj S i.val (H.trans (congrArg (alongDarts S b.val) E.symm)))
  subst b
  have P : i=j := Fin.ext E
  subst j
  rfl

noncomputable def FirstReturns.partition {D : Type} [Finite D] {S : DartPerms D} {R : Retains S}
    (F : FirstReturns R) (C : S.Connected) (K : ∃ a,R.keep a) : IntervalPosition F ≃ D :=
  Equiv.ofBijective _ ⟨F.spread_inj,F.spread_surj C K⟩

end AK3.SSeven.Curvature
