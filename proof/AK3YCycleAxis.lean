import AK3YCycleCoordinate

namespace AK3.YCycle

@[reducible] def len (q d : ℕ) : ℕ → ℕ
  | 0 => q
  | a+1 => len q d a*d

theorem len_eq (q d a : ℕ) : len q d a = q*d^a := by
  induction a with
  | zero => simp [len]
  | succ a ih =>
    change len q d a*d=q*d^(a+1)
    rw [ih,pow_succ,mul_assoc]

instance lenNonzero (q d : ℕ) [NeZero q] [NeZero d] (a : ℕ) : NeZero (len q d a) :=
  ⟨by rw [len_eq]; exact mul_ne_zero (NeZero.ne q) (pow_ne_zero _ (NeZero.ne d))⟩

abbrev Axis (q d : ℕ) := Σ a : ℕ, ℕ × ZMod (len q d a)

def axisAdd (q d : ℕ) (s : Axis q d) (n : ℕ) : Axis q d :=
  ⟨s.1,s.2.1,s.2.2+n⟩

def boundary (d : ℕ) : (ℕ ⊕ (ℕ × Fin d)) ≃ ℕ :=
  ((Equiv.sumCongr (Equiv.prodPUnit.{0,0} ℕ).symm (Equiv.refl _)).trans
    ((Equiv.prodSumDistrib ℕ PUnit (Fin d)).symm.trans
      ((Equiv.prodCongr (Equiv.refl ℕ)
          ((Equiv.sumComm _ _).trans
            ((Equiv.sumCongr (Equiv.refl _) (Equiv.equivPUnit (Fin 1)).symm).trans
              finSumFinEquiv))).trans (Nat.divModEquiv (d+1)).symm)))

def toPorts (q d : ℕ) [NeZero q] [NeZero d] (h : d.Coprime q) : Axis q d → Axis q d
  | ⟨0,c,z⟩ => ⟨0,boundary d (.inl c),unitShift q d h z⟩
  | ⟨1,c,z⟩ => let f := longShift q d z; ⟨0,boundary d (.inr (c,f.1)),f.2⟩
  | ⟨a+2,c,z⟩ => let f := longShift (len q d (a+1)) d z;
                   ⟨a+1,(Nat.divModEquiv d).symm (c,f.1),f.2⟩

def fromPorts (q d : ℕ) [NeZero q] [NeZero d] (h : d.Coprime q) : Axis q d → Axis q d
  | ⟨0,c,z⟩ =>
    match (boundary d).symm c with
    | .inl cc => ⟨0,cc,(unitShift q d h).symm z⟩
    | .inr (cc,b) => ⟨1,cc,(longShift q d).symm (b,z)⟩
  | ⟨a+1,c,z⟩ => let f := Nat.divModEquiv d c;
                  ⟨a+2,f.1,(longShift (len q d (a+1)) d).symm (f.2,z)⟩

def axisCodec (q d : ℕ) [NeZero q] [NeZero d] (h : d.Coprime q) : Axis q d ≃ Axis q d where
  toFun := toPorts q d h
  invFun := fromPorts q d h
  left_inv s := by
    rcases s with ⟨a,c,z⟩
    match a with
    | 0 => simp only [toPorts,fromPorts,Equiv.symm_apply_apply]
    | 1 => simp only [toPorts,fromPorts,Equiv.symm_apply_apply,Prod.mk.eta]
    | a+2 => simp only [toPorts,fromPorts,Equiv.apply_symm_apply,Equiv.symm_apply_apply,Prod.mk.eta]
  right_inv s := by
    rcases s with ⟨_|a,c,z⟩
    · cases hport : (boundary d).symm c with
      | inl cc =>
        have hc := congrArg (boundary d) hport
        rw [Equiv.apply_symm_apply] at hc
        simp only [fromPorts,hport,toPorts,Equiv.apply_symm_apply,←hc]
      | inr p =>
        rcases p with ⟨cc,b⟩
        have hc := congrArg (boundary d) hport
        rw [Equiv.apply_symm_apply] at hc
        simp only [fromPorts,hport,toPorts,Equiv.apply_symm_apply,←hc]
    · simp only [fromPorts,toPorts,Equiv.apply_symm_apply,Equiv.symm_apply_apply,Prod.mk.eta]

def axisOne (q d : ℕ) (s : Axis q d) : Axis q d :=
  ⟨s.1,s.2.1,s.2.2+1⟩

theorem axisAdd_one (q d : ℕ) (s : Axis q d) : axisAdd q d s 1 = axisOne q d s := by
  unfold axisAdd axisOne
  rw [Nat.cast_one]

theorem axisCodec_shift (q d : ℕ) [NeZero q] [NeZero d] (h : d.Coprime q) (s : Axis q d) :
    axisCodec q d h (axisAdd q d s d) = axisAdd q d (axisCodec q d h s) 1 := by
  rw [axisAdd_one]
  change toPorts q d h (axisAdd q d s d) = axisOne q d (toPorts q d h s)
  rcases s with ⟨a,c,z⟩
  match a with
  | 0 => simp only [axisAdd,axisOne,toPorts]
         rw [unitShift_add q d h z]; rfl
  | 1 => simp only [axisAdd,axisOne,toPorts]
         rw [longShift_add q d z]; rfl
  | a+2 => simp only [axisAdd,axisOne,toPorts]
           rw [longShift_add (len q d (a+1)) d z]; rfl

open Lean in
run_cmd do
  for d in [``axisCodec_shift] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"

end AK3.YCycle
