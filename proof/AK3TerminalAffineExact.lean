import AK3TerminalAffineModel
import Mathlib.Data.ZMod.Basic

namespace AK3.Terminal.Affine
open AK3.Class31Orbit (fQuot fx fy)
open MulOpposite
noncomputable section

abbrev Residue (m : ℕ) := ZMod (D m).toNat

theorem modulus_cast (m : ℕ) : ((D m).toNat:ℤ)=D m := Int.toNat_of_nonneg (D_nonneg m)

theorem D_vanishes (m : ℕ) : ((D m):Residue m)=0 := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2
  rw [modulus_cast]

def invThree (m : ℕ) : Residue m := ((-(D m/3):ℤ):Residue m)

theorem three_mul_inv (m : ℕ) (hm : 0<m) : (3:Residue m)*invThree m=1 := by
  have hz : (D m)%3=1 := D_mod3 hm
  have hi : (3:ℤ)*(-(D m/3))=1-D m := by omega
  have h := congrArg (fun i : ℤ => (i:Residue m)) hi
  push_cast at h
  rw [D_vanishes,sub_zero] at h
  simpa only [invThree,Int.cast_neg] using h

def lambda (m : ℕ) : Residue m := 4*invThree m

theorem lambda_rel (m : ℕ) (hm : 0<m) : lambda m*3=4 := by
  unfold lambda
  rw [mul_assoc,mul_comm (invThree m) 3,three_mul_inv m hm,mul_one]

theorem lambda_period (m : ℕ) (hm : 0<m) : lambda m^m=1 := by
  have h : (4:Residue m)^m=(3:Residue m)^m := by
    apply sub_eq_zero.mp
    simpa only [D,Int.cast_sub,Int.cast_pow,Int.cast_ofNat] using D_vanishes m
  unfold lambda
  rw [mul_pow,h,←mul_pow,three_mul_inv m hm,one_pow]

def model (m : ℕ) (hm : 0<m) : Model (Residue m) where
  slope := lambda m
  invSlope := lambda m^(m-1)
  invertible := by
    rw [←pow_succ',show m-1+1=m by omega,lambda_period m hm]
  relation := lambda_rel m hm

theorem model_kills_xpow (m : ℕ) (hm : 0<m) : (model m hm).image (fx^m)=1 := by
  apply unop_injective
  ext z
  change run ((model m hm).image (fx^m)) z=z
  rw [(model m hm).x_pow_action]
  change lambda m^m*z=z
  rw [lambda_period m hm,one_mul]

theorem cast_gate (w : List ℤ) :
    ((sum w):Residue w.length)=0 ↔ D w.length∣sum w := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd,modulus_cast]

/-- Any cyclic representative of the displayed positive spelling is
accepted exactly when its cleared chronological intercept vanishes. -/
theorem affine_identity_iff (w : List ℤ) (hm : 0<w.length) :
    (model w.length hm).image (word w)=1 ↔ D w.length∣sum w := by
  let M := model w.length hm
  constructor
  · intro hi
    have intercept : M.intercept w=0 := by
      have e := M.word_action w 0
      change M.image (word w)=1 at hi
      rw [hi,run_one,mul_zero,zero_add] at e
      exact e.symm
    have clear := M.cleared w
    rw [intercept,mul_zero] at clear
    apply (cast_gate w).1
    have l : invThree w.length*(3:Residue w.length)=1 := by
      rw [mul_comm,three_mul_inv _ hm]
    calc
      _ = (invThree w.length*3)*(sum w:Residue w.length) := by rw [l,one_mul]
      _ = _ := by rw [mul_assoc,← clear,mul_zero]
  · intro hd
    obtain ⟨t,_,hw⟩ := explicit_conjugator w hm hd
    rw [hw,map_mul,map_mul,map_inv,model_kills_xpow _ hm]
    group

theorem conjugacy_iff (w : List ℤ) (hm : 0<w.length) :
    (∃ c : fQuot, word w=c*fx^w.length*c⁻¹) ↔ D w.length∣sum w := by
  constructor
  · rintro ⟨c,hc⟩
    apply (affine_identity_iff w hm).1
    rw [hc,map_mul,map_mul,map_inv,model_kills_xpow _ hm]
    group
  · intro h
    obtain ⟨t,_,ht⟩ := explicit_conjugator w hm h
    exact ⟨fy^(3*t),ht⟩

theorem singleton_gate (a : ℤ) :
    D ([a]:List ℤ).length=1 ∧ D ([a]:List ℤ).length∣sum [a] := by
  have h : D ([a]:List ℤ).length=1 := by change D 1=1; decide
  exact ⟨h,by rw [h]; exact one_dvd _⟩

end
open Lean in
run_cmd do
  for d in [``three_mul_inv,``lambda_period,``model_kills_xpow,``cast_gate,
    ``affine_identity_iff,``conjugacy_iff,``singleton_gate] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"

end AK3.Terminal.Affine
