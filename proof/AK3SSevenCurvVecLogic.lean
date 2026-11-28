import AK3SSevenCurvMask

namespace AK3.SSeven.Curvature

abbrev VC := Fin 208

def unitVec : Nat := (65536^208-1)/65535
def allTop : Nat := unitVec*32768
def allHigh : Nat := unitVec*49152
def vsmall (u : Nat) : Prop := u &&& allHigh = 0

private theorem exact_masks :
    (List.finRange 208).all (fun i => decide (
      digit unitVec i=1 ∧ allTop.testBit (15+16*i.val)=true ∧
      allHigh.testBit (14+16*i.val)=true ∧ allHigh.testBit (15+16*i.val)=true))=true := by
  decide +kernel

theorem masks_at (i : VC) :
      digit unitVec i=1 ∧ allTop.testBit (15+16*i.val)=true ∧
      allHigh.testBit (14+16*i.val)=true ∧ allHigh.testBit (15+16*i.val)=true :=
  of_decide_eq_true (List.all_eq_true.mp exact_masks _ (List.mem_finRange i))

theorem vsmall_at (u : Nat) (U : vsmall u) (i : VC) : digit u i<16384 :=
  mask_small u allHigh i U (masks_at i).2.2.1 (masks_at i).2.2.2

theorem unit_at (d : Nat) (D : d<65536) (i : VC) :
    digit (unitVec*d) i=d :=
  scale_unit unitVec d i D (fun j h=> (masks_at ⟨j,lt_of_le_of_lt h i.isLt⟩).1)

theorem cert_packed (a b c mask : Nat) (i : VC)
    (A : vsmall a) (B : vsmall b) (C : vsmall c)
    (M : mask.testBit (15+16*i.val)=true)
    (Z : (a+b+c) &&& mask=0) :
    digit a i+digit b i+digit c i≤32767 :=
  packed_sound_local _ _ _ _ _
    (fun j h=>vsmall_at a A ⟨j,lt_of_le_of_lt h i.isLt⟩)
    (fun j h=>vsmall_at b B ⟨j,lt_of_le_of_lt h i.isLt⟩)
    (fun j h=>vsmall_at c C ⟨j,lt_of_le_of_lt h i.isLt⟩) M Z

theorem cert_packed_scalar (a b d mask : Nat) (i : VC)
    (A : vsmall a) (B : vsmall b) (D : d<16384)
    (M : mask.testBit (15+16*i.val)=true)
    (Z : (a+b+unitVec*d) &&& mask=0) :
    digit a i+digit b i+d≤32767 := by
  have D' : d<65536 := by omega
  have H := packed_sound_local a b (unitVec*d) mask i
    (fun j h=>vsmall_at a A ⟨j,lt_of_le_of_lt h i.isLt⟩)
    (fun j h=>vsmall_at b B ⟨j,lt_of_le_of_lt h i.isLt⟩)
    (fun j h=> (unit_at d D' ⟨j,lt_of_le_of_lt h i.isLt⟩).symm ▸ D) M Z
  simpa only [unit_at d D' i] using H

structure MVec where
  out : VC→Nat
  back : VC→Nat
  mask : Fin 5→Nat
  phase : VC→Fin 5

def bindWeight (d : Nat) (m : Option Int) : Prop :=
  match m with
  | none => d=0
  | some w => d≠0 ∧ (d:Int)=w+7500

def triGate (V : MVec) (i j : VC) : Bool :=
  let x := digit (V.out i) j
  if x=0 then true else
    let S := x+267
    decide (S<16384) &&
      decide ((V.out j+V.back i+unitVec*S) &&& V.mask (0-(V.phase i+V.phase j))=0)

theorem mvec_triangle (V : MVec) (M : VC→VC→Option Int) (a b c : VC) (x y z : Int)
    (A : M a b=some x) (B : M b c=some y) (C : M c a=some z)
    (R : V.phase a+V.phase b+V.phase c=0)
    (L : bindWeight (digit (V.out a) b) (M a b))
    (N : bindWeight (digit (V.out b) c) (M b c))
    (P : bindWeight (digit (V.back a) c) (M c a))
    (Q : (V.mask (V.phase c)).testBit (15+16*c.val)=true)
    (S : vsmall (V.out b)) (T : vsmall (V.back a))
    (U : triGate V a b=true) : x+y+z≤10000 := by
  have J : 0-(V.phase a+V.phase b)=V.phase c := by
    exact (eq_sub_of_add_eq ((add_comm (V.phase c) (V.phase a+V.phase b)).trans R)).symm
  simp only [A,B,C,bindWeight] at L N P
  simp only [triGate,ite_eq_right L.1,J,Bool.and_eq_true,decide_eq_true_eq] at U
  have F := cert_packed_scalar _ _ _ _ c S T U.1 Q U.2
  omega

end AK3.SSeven.Curvature
