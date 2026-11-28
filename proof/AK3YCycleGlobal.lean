import AK3YCycleAxis

namespace AK3.YCycle

abbrev Point := Σ b : ℕ, Axis (4^b) 3
abbrev Flipped := Σ a : ℕ, Axis (3^a) 4

private theorem len_flip (a b : ℕ) : len (4^b) 3 a = len (3^a) 4 b := by
  rw [len_eq,len_eq,mul_comm]

def transpose : Point ≃ Flipped where
  toFun w := ⟨w.2.1,w.1,w.2.2.1,ZMod.ringEquivCongr (len_flip w.2.1 w.1) w.2.2.2⟩
  invFun w := ⟨w.2.1,w.1,w.2.2.1,(ZMod.ringEquivCongr (len_flip w.1 w.2.1)).symm w.2.2.2⟩
  left_inv w := by
    rcases w with ⟨b,a,c,z⟩
    change (⟨b,a,c,(ZMod.ringEquivCongr (len_flip a b)).symm
      (ZMod.ringEquivCongr (len_flip a b) z)⟩:Point)=⟨b,a,c,z⟩
    rw [RingEquiv.symm_apply_apply]
  right_inv w := by
    rcases w with ⟨a,b,c,z⟩
    change (⟨a,b,c,ZMod.ringEquivCongr (len_flip a b)
      ((ZMod.ringEquivCongr (len_flip a b)).symm z)⟩:Flipped)=⟨a,b,c,z⟩
    rw [RingEquiv.apply_symm_apply]

def pointAdd (w : Point) (n : ℕ) : Point := ⟨w.1,axisAdd _ _ w.2 n⟩

theorem transpose_add (w : Point) (n : ℕ) :
    transpose (pointAdd w n)=⟨(transpose w).1,axisAdd _ _ (transpose w).2 n⟩ := by
  rcases w with ⟨b,a,c,z⟩
  change (⟨a,b,c,ZMod.ringEquivCongr (len_flip a b) (z+n)⟩:Flipped)=
    ⟨a,b,c,ZMod.ringEquivCongr (len_flip a b) z+n⟩
  rw [map_add,map_natCast]

private theorem cp3 (b : ℕ) : Nat.Coprime 3 (4^b) :=
  (show Nat.Coprime 3 4 by decide).pow_right b
private theorem cp4 (a : ℕ) : Nat.Coprime 4 (3^a) :=
  (show Nat.Coprime 4 3 by decide).pow_right a

def encode3 : Point ≃ Point :=
  Equiv.sigmaCongrRight (fun b => axisCodec (4^b) 3 (cp3 b))

def encode4 : Point ≃ Point :=
  transpose.trans ((Equiv.sigmaCongrRight (fun a => axisCodec (3^a) 4 (cp4 a))).trans transpose.symm)

theorem encode3_add (w : Point) :
    encode3 (pointAdd w 3)=pointAdd (encode3 w) 1 := by
  rcases w with ⟨b,w⟩
  exact congrArg (Sigma.mk b) (axisCodec_shift (4^b) 3 (cp3 b) w)

theorem encode4_add (w : Point) :
    encode4 (pointAdd w 4)=pointAdd (encode4 w) 1 := by
  let codec : Flipped ≃ Flipped :=
    Equiv.sigmaCongrRight (fun a => axisCodec (3^a) 4 (cp4 a))
  have ce (p : Point) : transpose (encode4 p) = codec (transpose p) :=
    transpose.apply_symm_apply (codec (transpose p))
  apply transpose.injective
  rw [ce,transpose_add (encode4 w),ce,transpose_add w]
  generalize transpose w = q
  rcases q with ⟨a,v⟩
  exact congrArg (Sigma.mk a) (axisCodec_shift (3^a) 4 (cp4 a) v)

def portCycle : Equiv.Perm ℕ :=
  (Equiv.swap 0 4).trans ((Equiv.swap 0 1).trans (Equiv.swap 0 3))

def portFlip (a b : ℕ) : Equiv.Perm ℕ :=
  if a=0 ∧ b=0 then portCycle else Equiv.refl _

def twistPorts : Equiv.Perm Point :=
  Equiv.sigmaCongrRight (fun b =>
    Equiv.sigmaCongrRight (fun a =>
      Equiv.prodCongr (portFlip a b) (Equiv.refl _)))

theorem twist_add (w : Point) (n : ℕ) :
    twistPorts (pointAdd w n)=pointAdd (twistPorts w) n := by
  rcases w with ⟨b,a,c,z⟩
  rfl

def xp : Equiv.Perm Point := encode3.trans (twistPorts.trans encode4.symm)

theorem xp_shift (w : Point) : xp (pointAdd w 3)=pointAdd (xp w) 4 := by
  apply encode4.injective
  unfold xp
  simp only [Equiv.trans_apply,Equiv.apply_symm_apply,encode3_add,encode4_add,twist_add]

def yp : Equiv.Perm Point where
  toFun w := pointAdd w 1
  invFun w := ⟨w.1,w.2.1,w.2.2.1,w.2.2.2-1⟩
  left_inv w := by
    rcases w with ⟨b,a,c,z⟩
    exact congrArg (fun z' : ZMod (len (4^b) 3 a) => (⟨b,a,c,z'⟩:Point))
      (by change z+(1:ℕ)-1=z; rw [Nat.cast_one,add_sub_cancel_right])
  right_inv w := by
    rcases w with ⟨b,a,c,z⟩
    exact congrArg (fun z' : ZMod (len (4^b) 3 a) => (⟨b,a,c,z'⟩:Point))
      (by change z-1+(1:ℕ)=z; rw [Nat.cast_one,sub_add_cancel])

theorem yp_power (w : Point) (n : ℕ) : (yp^n) w = pointAdd w n := by
  induction n with
  | zero =>
    cases w with | mk b w =>
      cases w with | mk a w =>
        rcases w with ⟨c,z⟩
        change (⟨b,a,c,z⟩:Point)=⟨b,a,c,z+(0:ℕ)⟩
        simp
  | succ n ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,ih]
    rcases w with ⟨b,a,c,z⟩
    change (⟨b,a,c,(z+(n:ℕ))+(1:ℕ)⟩:Point)=⟨b,a,c,z+((n+1:ℕ):ZMod _)⟩
    rw [Nat.cast_add,add_assoc]

theorem xp_yp_relation (w : Point) : xp ((yp^3) w) = (yp^4) (xp w) := by
  rw [yp_power,yp_power,xp_shift]

open Lean in
run_cmd do
  for d in [``encode3_add,``encode4_add,``xp_shift,``xp_yp_relation] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"

end AK3.YCycle
