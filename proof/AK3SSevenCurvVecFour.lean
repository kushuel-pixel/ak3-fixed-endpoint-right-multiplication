import AK3SSevenCurvTriCheck

namespace AK3.SSeven.Curvature

structure HalfVec where
  forward : VC→Fin 5→Nat
  backward : VC→Fin 5→Nat

def halfCompl (p : Nat) : Nat := unitVec * 17767-p

def halfOK (p : Nat) : Bool :=
  decide (p &&& allHigh=0 ∧ halfCompl p &&& allHigh=0 ∧ halfCompl p+p=unitVec*17767)

theorem halfOK_s (p : Nat) (H : halfOK p=true) :
    vsmall p ∧ vsmall (halfCompl p) ∧ halfCompl p+p=unitVec*17767 := by
  simpa only [halfOK,vsmall,decide_eq_true_eq] using H

theorem half_compl_digit (p : Nat) (i : VC) (H : halfOK p=true) :
    digit (halfCompl p) i + digit p i=17767 := by
  obtain ⟨A,B,C⟩ := halfOK_s p H
  have E := sum_digit (halfCompl p) p 0 i
    (fun j hj=>vsmall_at _ B ⟨j,lt_of_le_of_lt hj i.isLt⟩)
    (fun j hj=>vsmall_at _ A ⟨j,lt_of_le_of_lt hj i.isLt⟩)
    (fun j _=>by simp [digit])
  simpa only [Nat.add_zero,C,unit_at 17767 (by decide) i,show digit 0 i=0 by simp [digit]] using E.symm

def halfGate (p row x : Nat) : Bool :=
  if x=0 then true else
    decide ((row+halfCompl p+unitVec*x) &&& allTop=0)

theorem halfGate_sound (p row x : Nat) (i : VC) (L : x≠0) (S : x<16384)
    (R : vsmall row) (H : halfOK p=true) (F : halfGate p row x=true) :
    (digit row i : Int)+x-15000 ≤ digit p i := by
  have A := halfOK_s p H
  have E := half_compl_digit p i H
  simp only [halfGate,ite_eq_right L,decide_eq_true_eq] at F
  have K := cert_packed_scalar row (halfCompl p) x allTop i R A.2.1 S (masks_at i).2.1 F
  omega

def retGate (V : MVec) (P : HalfVec) (a : VC) (r s : Fin 5) : Bool :=
  decide ((P.forward a r+P.backward a s+unitVec*12767)
      &&& V.mask (0-(V.phase a+r+s))=0)

theorem retGate_sound (V : MVec) (P : HalfVec) (a c : VC) (r s : Fin 5)
    (O : V.phase a + r + V.phase c + s=0)
    (Z : (V.mask (V.phase c)).testBit (15+16*c.val)=true)
    (B : halfOK (P.forward a r)=true) (C : halfOK (P.backward a s)=true)
    (H : retGate V P a r s=true) :
    digit (P.forward a r) c+digit (P.backward a s) c≤20000 := by
  have R : V.phase c + (V.phase a+r+s)=0 := by
    convert O using 1; abel
  have E : 0-(V.phase a+r+s)=V.phase c := (eq_sub_of_add_eq R).symm
  simp only [retGate,E,decide_eq_true_eq] at H
  have T := cert_packed_scalar _ _ _ _ c (halfOK_s _ B).1 (halfOK_s _ C).1
    (by decide : 12767<16384) Z H
  omega

def fourCheckAt (V : MVec) (P : HalfVec) (a : VC) : Bool :=
  (List.finRange 5).all (fun r =>
    halfOK (P.forward a r) && halfOK (P.backward a r) &&
    (List.finRange 5).all (fun s=>retGate V P a r s)) &&
  (List.finRange 208).all (fun b =>
    halfGate (P.forward a (V.phase b)) (V.out b) (digit (V.out a) b) &&
    halfGate (P.backward a (V.phase b)) (V.back b) (digit (V.back a) b))

theorem triCheck_data (V : MVec) (M : VC→VC→Option Int)
    (OK : ∀ i, triCheckAt V M i=true) (i j : VC) :
    bindWeight (digit (V.out i) j) (M i j) ∧ bindWeight (digit (V.back i) j) (M j i) ∧
    vsmall (V.out i) ∧ vsmall (V.back i) ∧ (V.mask (V.phase i)).testBit (15+16*i.val)=true := by
  have P := OK i
  simp only [triCheckAt,Bool.and_eq_true,decide_eq_true_eq] at P
  have J := List.all_eq_true.mp P.2 j (List.mem_finRange j)
  simp only [Bool.and_eq_true] at J
  exact ⟨weightOK_sound _ _ J.1.2,weightOK_sound _ _ J.2,P.1.1.1,P.1.1.2,P.1.2⟩

theorem fourCheck_sound (V : MVec) (P : HalfVec) (M : VC→VC→Option Int)
    (T : ∀ i, triCheckAt V M i=true) (F : ∀ i, fourCheckAt V P i=true)
    (a b c d : VC) (u v w x : Int)
    (A : M a b=some u) (B : M b c=some v) (C : M c d=some w) (D : M d a=some x)
    (R : V.phase a + V.phase b + V.phase c + V.phase d=0) :
    u+v+w+x≤20000 := by
  have H := F a
  simp only [fourCheckAt,Bool.and_eq_true] at H
  have fb := List.all_eq_true.mp H.1 (V.phase b) (List.mem_finRange _)
  have fd := List.all_eq_true.mp H.1 (V.phase d) (List.mem_finRange _)
  have gb := List.all_eq_true.mp H.2 b (List.mem_finRange _)
  have gd := List.all_eq_true.mp H.2 d (List.mem_finRange _)
  simp only [Bool.and_eq_true] at fb fd gb gd
  obtain ⟨oab,_,oa,ia,_⟩ := triCheck_data V M T a b
  obtain ⟨obc,_,ob,_,_⟩ := triCheck_data V M T b c
  obtain ⟨_,idc,_,id,_⟩ := triCheck_data V M T d c
  obtain ⟨_,iad,_,_,_⟩ := triCheck_data V M T a d
  obtain ⟨_,_,_,_,mc⟩ := triCheck_data V M T c c
  simp only [A,B,C,D,bindWeight] at oab obc idc iad
  have U := halfGate_sound _ _ _ c oab.1 (vsmall_at _ oa b) ob fb.1.1 gb.1
  have W := halfGate_sound _ _ _ c iad.1 (vsmall_at _ ia d) id fd.1.2 gd.2
  have Y := retGate_sound _ _ a c (V.phase b) (V.phase d) R mc fb.1.1 fd.1.2
    (List.all_eq_true.mp fb.2 (V.phase d) (List.mem_finRange _))
  omega

end AK3.SSeven.Curvature
