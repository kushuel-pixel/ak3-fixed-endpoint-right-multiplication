import AK3RestartBandChains

namespace AK3.RestartTrace
open AK3.Class31Orbit (fQuot fx fy)
open AK3.RestartCoset
open AK3.RestartBands (chain_x chain_yPow)
noncomputable section

variable (J : Subgroup fQuot)

def z (k : ℤ) : fQuot := fx * fy^k * fx * fy^(-1:ℤ) * fx⁻¹ * fy

def secondSource (k : ℤ) (q : Cos J) : Cos J :=
  rightMove J (fy^k) (rightMove J fx q)

def negativeTarget (k : ℤ) (q : Cos J) : Cos J :=
  rightMove J (fy^(-1:ℤ)) (rightMove J fx (secondSource J k q))

def negativeSource (k : ℤ) (q : Cos J) : Cos J :=
  rightMove J fx⁻¹ (negativeTarget J k q)

def nextCos (k : ℤ) (q : Cos J) : Cos J :=
  rightMove J fy (negativeSource J k q)

def blockChain (k : ℤ) (q : Cos J) : Chains J :=
  edgeWeight J q + edgeWeight J (secondSource J k q) -
    edgeWeight J (negativeSource J k q)

theorem negative_endpoint (k : ℤ) (q : Cos J) :
    rightMove J fx (negativeSource J k q) = negativeTarget J k q := by
  unfold negativeSource
  rw [← rightMove_mul,inv_mul_cancel,rightMove_one]

theorem negative_step (q : Cos J) :
    chainAt J fx⁻¹ q = -edgeWeight J (rightMove J fx⁻¹ q) := by
  have e := chainAt_mul J fx⁻¹ fx q
  rw [inv_mul_cancel,chainAt_one,chain_x] at e
  calc
    _ = (chainAt J fx⁻¹ q + edgeWeight J (rightMove J fx⁻¹ q)) -
        edgeWeight J (rightMove J fx⁻¹ q) := by abel
    _ = _ := by rw [← e,zero_sub]

theorem nextCos_exact (k : ℤ) (q : Cos J) : rightMove J (z k) q = nextCos J k q := by
  simp only [z,nextCos,negativeSource,negativeTarget,secondSource,rightMove_mul]

theorem blockChain_exact (k : ℤ) (q : Cos J) :
    chainAt J (z k) q = blockChain J k q := by
  have hY (c : Cos J) : chainAt J fy c = 0 := by
    simpa only [zpow_one] using chain_yPow J 1 c
  simp only [z,chainAt_mul,chain_yPow,chain_x,negative_step,hY,rightMove_mul,add_zero,
    blockChain,negativeSource,negativeTarget,secondSource,sub_eq_add_neg]

def blockCos (k : ℤ) (q : Cos J) (n : ℕ) : Cos J :=
  rightMove J ((z k)^n) q

theorem blockCos_zero (k : ℤ) (q : Cos J) : blockCos J k q 0 = q := by
  rw [blockCos,pow_zero,rightMove_one]

theorem blockCos_succ (k : ℤ) (q : Cos J) (n : ℕ) :
    blockCos J k q (n+1) = nextCos J k (blockCos J k q n) := by
  simp only [blockCos,pow_succ,rightMove_mul,nextCos_exact]

/-- Chronological sum over precisely the first n blocks. -/
def signedSum (k : ℤ) (q : Cos J) : ℕ → Chains J
  | 0 => 0
  | n+1 => signedSum k q n + blockChain J k (blockCos J k q n)

theorem power_chain_exact (k : ℤ) (q : Cos J) (n : ℕ) :
    chainAt J ((z k)^n) q = signedSum J k q n := by
  induction n with
  | zero => rw [pow_zero,chainAt_one,signedSum]
  | succ n ih => rw [pow_succ,chainAt_mul,ih,blockChain_exact,signedSum]; rfl

def cyclicNext (n endAt : ℕ) : ℕ := if n+1<endAt then n+1 else 0

theorem closed_cyclic_adjacency (k : ℤ) (q : Cos J)
    (m n : ℕ) (hn : n < m) (hclose : rightMove J ((z k)^m) q = q) :
    nextCos J k (blockCos J k q n) = blockCos J k q (cyclicNext n m) := by
  rw [← blockCos_succ]
  unfold cyclicNext
  split
  · rfl
  · have hm : n+1=m := by omega
    rw [hm,blockCos_zero]
    exact hclose

end
open Lean in
run_cmd do
  for n in [``negative_endpoint,``blockChain_exact,``nextCos_exact,
      ``power_chain_exact,``closed_cyclic_adjacency] do
    let used ← Lean.collectAxioms n
    unless used.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartTrace
