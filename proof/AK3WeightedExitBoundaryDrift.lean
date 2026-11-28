import AK3WeightedExitThree

namespace AK3.WeightedExit
open AK3.Class31Orbit (fQuot fPi fx fy)
open AK3.RestartExit (project)
open Verify.AtomicSemantics (evalState)
open MulOpposite
noncomputable section

def runQ (g : fQuot) (p : State) : State := run (quotientAction g) p

theorem runQ_mul (a b : fQuot) (p : State) : runQ (a*b) p=runQ b (runQ a p) := by
  unfold runQ
  rw [map_mul,run_mul]

def shiftY (p : State) (j : ℤ) : State := ((p.1.1,p.1.2+j),p.2)

private theorem shiftY_add (p : State) (j k : ℤ) : shiftY (shiftY p j) k=shiftY p (j+k) := by
  simp only [shiftY,add_assoc]

private theorem shiftY_zero (p : State) : shiftY p 0=p := by
  simp only [shiftY,add_zero]

private theorem y_nat_shift (p : State) (n : ℕ) : run ((op Ylift)^n) p=shiftY p n := by
  induction n with
  | zero => rw [pow_zero,run_one]; exact (shiftY_zero p).symm
  | succ n ih =>
    rw [pow_succ,run_mul,ih]
    change shiftY (shiftY p n) 1=shiftY p (n+1:ℕ)
    rw [shiftY_add]
    rfl

private theorem y_int_shift (p : State) (j : ℤ) : run ((op Ylift)^j) p=shiftY p j := by
  cases j with
  | ofNat n =>
    change run ((op Ylift)^(n:ℤ)) p=shiftY p n
    rw [zpow_natCast]
    exact y_nat_shift p n
  | negSucc n =>
    rw [show (Int.negSucc n:ℤ)=-((n+1:ℕ):ℤ) by omega,zpow_neg,zpow_natCast]
    have h := y_nat_shift (run ((op Ylift)^(n+1:ℕ))⁻¹ p) (n+1)
    rw [←run_mul,inv_mul_cancel,run_one] at h
    calc
      _ = shiftY (shiftY (run ((op Ylift)^(n+1:ℕ))⁻¹ p) (n+1:ℕ)) (-((n+1:ℕ):ℤ)) := by
        rw [shiftY_add,add_neg_cancel,shiftY_zero]
      _ = _ := by rw [←h]

theorem y_pow_shift (p : State) (j : ℤ) : runQ (fy^j) p=shiftY p j := by
  unfold runQ
  rw [map_zpow,quotient_y]
  exact y_int_shift p j

def r : fQuot := (project (evalState AK3.Class31Route.S)).2

theorem r_word : r=fx*fx*fy^(-5:ℤ)*fx⁻¹*fy^(5:ℤ) := by
  have e : (evalState AK3.Class31Route.S).2 =
      Verify.x*Verify.x*Verify.y^(-5:ℤ)*Verify.x⁻¹*Verify.y^(5:ℤ) := by decide +kernel
  change fPi (evalState AK3.Class31Route.S).2=_
  rw [e,map_mul,map_mul,map_mul,map_mul,map_inv,map_zpow,map_zpow]
  rfl

private def port (w : Point) : ℤ := 3*w.1+w.2%3
private def down5 (w : Point) : Point := (w.1,w.2-5)
private def up5 (w : Point) : Point := (w.1,w.2+5)

private theorem w_val (w : Point) : weight w=1+(if port w=1 then 1 else 0) := rfl

private theorem x_sym (w : Point) (l : ℤ) :
    runQ fx (w,l)=(xp w,l+weight w) := by
  unfold runQ
  rw [quotient_x]
  rfl

private theorem x_inv_sym (w : Point) (l : ℤ) :
    runQ fx⁻¹ (w,l)=(xp.symm w,l-weight (xp.symm w)) := by
  unfold runQ
  rw [map_inv,quotient_x]
  rfl

private theorem r_apply (w : Point) (l : ℤ) :
    let t := xp.symm (down5 (xp (xp w)))
    runQ r (w,l)=(up5 t,l+weight w+weight (xp w)-weight t) := by
  dsimp only
  rw [r_word,runQ_mul,runQ_mul,runQ_mul,runQ_mul,x_sym,x_sym,y_pow_shift,y_pow_shift _ (-5)]
  change shiftY (runQ fx⁻¹ (down5 (xp (xp w)), l+weight w+weight (xp w))) 5=_
  rw [x_inv_sym]
  rfl

private theorem port_one_shape (w : Point) (h : port w=1) :
    ∃ a : ℤ, w=(0,3*a+1) := by
  rcases w with ⟨x,y⟩
  change 3*x+y%3=1 at h
  exact ⟨y/3,Prod.ext (by omega) (by omega)⟩

theorem r_drift_nondecreasing (p : State) : p.2≤(runQ r p).2 := by
  rcases p with ⟨w,l⟩
  rw [r_apply]
  simp only [w_val]
  split <;> split <;> split <;> omega

theorem r_drift_positive_if_port_one (p : State) (h : port p.1=1) :
    p.2<(runQ r p).2 := by
  rcases p with ⟨w,l⟩
  rw [r_apply]
  simp only [w_val, h, ite_true]
  split <;> split <;> omega

/-- Equal label implies the residual inverse-x step recovered its exceptional
input port 1. Undoing the final y shift then locates the zero-drift output. -/
theorem r_zero_drift_output (p : State) (hz : (runQ r p).2=p.2) :
    ∃ a : ℤ, (runQ r p).1=(0,3*a) := by
  rcases p with ⟨w,l⟩
  let t := xp.symm (down5 (xp (xp w)))
  have hl : l+weight w+weight (xp w)-weight t=l := by
    rw [r_apply] at hz
    exact hz
  have ht : port t=1 := by
    rw [w_val,w_val,w_val] at hl
    by_contra h
    simp only [h,ite_false] at hl
    split at hl <;> split at hl <;> omega
  obtain ⟨a,ha⟩ := port_one_shape t ht
  refine ⟨a+2,?_⟩
  rw [r_apply]
  change up5 t=(0,3*(a+2))
  rw [ha]
  apply Prod.ext
  · rfl
  · change 3*a+1+5=3*(a+2)
    omega

def rShift (j : ℤ) : fQuot := fy^j*r*(fy^j)⁻¹

private theorem shifted_r_label (p : State) (j : ℤ) :
    (runQ (rShift j) p).2=(runQ r (shiftY p j)).2 := by
  unfold rShift
  rw [runQ_mul,runQ_mul,←zpow_neg,y_pow_shift,y_pow_shift]
  rfl

theorem shifted_r_nondecreasing (p : State) (j : ℤ) :
    p.2≤(runQ (rShift j) p).2 := by
  rw [shifted_r_label]
  exact r_drift_nondecreasing (shiftY p j)

theorem r_mul_shift_positive (p : State) (j : ℤ) (hj : j%3=1) :
    p.2<(runQ (r*rShift j) p).2 := by
  rw [runQ_mul]
  have h := r_drift_nondecreasing p
  rcases lt_or_eq_of_le h with h|h
  · exact h.trans_le (shifted_r_nondecreasing _ j)
  · obtain ⟨a,ha⟩ := r_zero_drift_output p h.symm
    have port1 : port (shiftY (runQ r p) j).1=1 := by
      change port (((runQ r p).1.1),((runQ r p).1.2)+j)=1
      rw [ha]
      change 3*0+(3*a+j)%3=1
      omega
    have hp := r_drift_positive_if_port_one _ port1
    rw [shifted_r_label, h]
    exact hp

theorem r_mul_shift_sq_positive (p : State) (j : ℤ) (hj : j%3=1) :
    p.2<(runQ (r*(rShift j)^2) p).2 := by
  rw [pow_two,←mul_assoc,runQ_mul]
  exact (r_mul_shift_positive p j hj).trans_le (shifted_r_nondecreasing _ j)

end
open Lean in
run_cmd do
  for d in [``r_word,``y_pow_shift,``r_drift_nondecreasing,``r_zero_drift_output,
      ``r_mul_shift_positive,``r_mul_shift_sq_positive] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.WeightedExit
