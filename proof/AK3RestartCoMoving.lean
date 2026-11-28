import AK3RestartBandChains
import AK3Class31Height
import Mathlib.Tactic.Group

namespace AK3.RestartHistory
open AK3.Class31Orbit (fQuot fPi)
open AK3.Class31Height (exponent exponent_mul exponent_inv)
open AK3.RestartCoset
open AK3.RestartBands
noncomputable section

def expPair (w : Verify.F) : ℤ×ℤ := (exponent 0 w, exponent 1 w)
theorem exp_mul (w v : Verify.F) : expPair (w*v) = expPair w + expPair v :=
  Prod.ext (exponent_mul 0 w v) (exponent_mul 1 w v)
theorem exp_inv (w : Verify.F) : expPair w⁻¹ = -expPair w :=
  Prod.ext (exponent_inv 0 w) (exponent_inv 1 w)

theorem exp_conj (d w : Verify.F) : expPair (d*w*d⁻¹) = expPair w := by
  rw [exp_mul,exp_mul,exp_inv]
  abel

def Good (J : Subgroup fQuot) (l : (ℤ×ℤ) →+ Chains J) (w : Verify.F) : Prop :=
  fPi w ∈ J ∧ Cbase J (fPi w) = l (expPair w)

theorem good_mul (J : Subgroup fQuot) (l : (ℤ×ℤ) →+ Chains J)
    {a b : Verify.F} (ha : Good J l a) (hb : Good J l b) : Good J l (a*b) := by
  unfold Good
  rw [map_mul,exp_mul,Cbase_mul_fix J _ _ ha.1,ha.2,hb.2,map_add]
  exact ⟨J.mul_mem ha.1 hb.1,rfl⟩

theorem good_inv (J : Subgroup fQuot) (l : (ℤ×ℤ) →+ Chains J)
    {a : Verify.F} (ha : Good J l a) : Good J l a⁻¹ := by
  unfold Good
  rw [map_inv,exp_inv,Cbase_inv_fix J _ ha.1,ha.2,map_neg]
  exact ⟨J.inv_mem ha.1,rfl⟩

theorem good_conj (J : Subgroup fQuot) (l : (ℤ×ℤ) →+ Chains J)
    {d a : Verify.F} (hd : fPi d∈J) (ha : Good J l a) : Good J l (d*a*d⁻¹) := by
  refine ⟨by rw [map_mul,map_mul,map_inv]; exact J.mul_mem (J.mul_mem hd ha.1) (J.inv_mem hd),?_⟩
  rw [map_mul,map_mul,map_inv,exp_conj,
    Cbase_mul_fix J _ _ (J.mul_mem hd ha.1),Cbase_mul_fix J _ _ hd,
    Cbase_inv_fix J _ hd,ha.2]
  abel

structure Frame where
  t : Verify.F
  u : Verify.F
  v : Verify.F

def actual (r : Frame) : Verify.F × Verify.F :=
  (r.t*r.u*r.t⁻¹,r.t*r.v*r.t⁻¹)

def delta (r : Frame) (c1 c2 : Verify.F) : Verify.F := r.t⁻¹*c1⁻¹*c2*r.t

def reframe (r : Frame) (c1 c2 : Verify.F) : Frame :=
  ⟨c1*r.t,r.u,delta r c1 c2 * r.v * (delta r c1 c2)⁻¹⟩

theorem reframe_actual (r : Frame) (c1 c2 : Verify.F) :
    actual (reframe r c1 c2) =
      (c1*(actual r).1*c1⁻¹,c2*(actual r).2*c2⁻¹) := by
  apply Prod.ext
  · simp only [actual,reframe]
    group
  · simp only [actual,reframe,delta]
    group

inductive Move where
  | leftInv | rightInv | leftRight | rightLeft | leftDiv | rightDiv | swap

def nielsen (r : Frame) : Move → Frame
  | .leftInv => {r with u := r.u⁻¹}
  | .rightInv => {r with v := r.v⁻¹}
  | .leftRight => {r with u := r.u*r.v}
  | .rightLeft => {r with v := r.v*r.u}
  | .leftDiv => {r with u := r.u*r.v⁻¹}
  | .rightDiv => {r with v := r.v*r.u⁻¹}
  | .swap => {r with u := r.v, v := r.u}

def pairGood (J : Subgroup fQuot) (l : (ℤ×ℤ) →+ Chains J) (r : Frame) : Prop :=
  Good J l r.u ∧ Good J l r.v

theorem nielsen_good (J : Subgroup fQuot) (l : (ℤ×ℤ) →+ Chains J)
    (r : Frame) (m : Move) (h : pairGood J l r) : pairGood J l (nielsen r m) := by
  cases m
  · exact ⟨good_inv J l h.1,h.2⟩
  · exact ⟨h.1,good_inv J l h.2⟩
  · exact ⟨good_mul J l h.1 h.2,h.2⟩
  · exact ⟨h.1,good_mul J l h.2 h.1⟩
  · exact ⟨good_mul J l h.1 (good_inv J l h.2),h.2⟩
  · exact ⟨h.1,good_mul J l h.2 (good_inv J l h.1)⟩
  · exact ⟨h.2,h.1⟩

inductive Step (J : Subgroup fQuot) : Frame → Frame → Prop
  | nl (r : Frame) (m : Move) : Step J r (nielsen r m)
  | cc (r : Frame) (c1 c2 : Verify.F) (h : fPi (delta r c1 c2) ∈ J) :
      Step J r (reframe r c1 c2)

inductive History (J : Subgroup fQuot) (start : Frame) : Frame → Prop
  | nil : History J start start
  | snoc {r s : Frame} : History J start r → Step J r s → History J start s

theorem history_good (J : Subgroup fQuot) (l : (ℤ×ℤ) →+ Chains J)
    {r s : Frame} (h : History J r s) (hr : pairGood J l r) : pairGood J l s := by
  induction h with
  | nil => exact hr
  | snoc _ hs ih =>
    cases hs with
    | nl m => exact nielsen_good J l _ m ih
    | cc _ _ hd => exact ⟨ih.1,good_conj J l hd ih.2⟩

end
open Lean in
run_cmd do
  for n in [``reframe_actual,``history_good,``good_conj] do
    let used ← Lean.collectAxioms n
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartHistory
