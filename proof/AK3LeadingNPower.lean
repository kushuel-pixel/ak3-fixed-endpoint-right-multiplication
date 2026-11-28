import AK3WeightedExitHNNClose

namespace AK3.WeightedExit.HNNBinding
open AK3.Class31Orbit (fQuot)
open AK3.RestartExit (xY)
open HNNLength
noncomputable section

private theorem power_compare_nat (s t : List BrittonSpelling.Segment)
    (hs : BrittonSpelling.cyclicOK s=true) (ht : BrittonSpelling.cyclicOK t=true)
    (m : ℕ) (hm : 0<m) (c : fQuot)
    (h : (BrittonSpelling.eval s)^m=c*(BrittonSpelling.eval t)^m*c⁻¹) :
    s.length=t.length := by
  let d : HNNExtension.NormalWord.TransversalPair Base A4 B3 :=
    Classical.choice (HNNExtension.NormalWord.TransversalPair.nonempty Base A4 B3)
  let xs := s.map enc
  let ys := t.map enc
  have hx : @Cyclic Base _ A4 B3 xs := enc_cyclic s hs
  have hy : @Cyclic Base _ A4 B3 ys := enc_cyclic t ht
  have mapped := congrArg quotient h
  simp only [quotient.map_mul,quotient.map_inv,quotient.map_pow,enc_word] at mapped
  change (word phi xs)^m=quotient c*(word phi ys)^m*(quotient c)⁻¹ at mapped
  have compare (a b : Letters Base) (ha : @Cyclic Base _ A4 B3 a)
      (hb : @Cyclic Base _ A4 B3 b) (z : Target)
      (eq : (word phi a)^m=z*(word phi b)^m*z⁻¹) : a.length≤b.length := by
    let C := len phi d z+len phi d z⁻¹
    let n := C+1
    have bound := conjugate_pow_bounded phi d _ _ z eq n
    rw [←pow_mul,←pow_mul,cyclic_grows phi d _ ha,cyclic_grows phi d _ hb] at bound
    change (m*n)*a.length≤(m*n)*b.length+C at bound
    by_contra nope
    have one : b.length+1≤a.length := by omega
    have product := Nat.mul_le_mul_left (m*n) one
    rw [Nat.mul_add,Nat.mul_one] at product
    have mone : 1≤m := hm
    have siz : n≤m*n := by simpa only [one_mul] using Nat.mul_le_mul_right n mone
    change C+1≤m*n at siz
    omega
  have inv_eq : (word phi ys)^m=(quotient c)⁻¹*(word phi xs)^m*((quotient c)⁻¹)⁻¹ := by
    rw [mapped]
    group
  have e := Nat.le_antisymm (compare xs ys hx hy _ mapped) (compare ys xs hy hx _ inv_eq)
  simpa only [xs,ys,List.length_map] using e

/-- Any common nonzero signed power retains the cyclic stable-letter
length distinction. This uses exact repeated-word length, not degree alone. -/
theorem cyclic_power_compare (s t : List BrittonSpelling.Segment)
    (hs : BrittonSpelling.cyclicOK s=true) (ht : BrittonSpelling.cyclicOK t=true)
    (e : ℤ) (he : e≠0) (c : fQuot)
    (h : (BrittonSpelling.eval s)^e=c*(BrittonSpelling.eval t)^e*c⁻¹) :
    s.length=t.length := by
  cases e with
  | ofNat m =>
    change (BrittonSpelling.eval s)^(m:ℤ)=c*(BrittonSpelling.eval t)^(m:ℤ)*c⁻¹ at h
    rw [zpow_natCast,zpow_natCast] at h
    exact power_compare_nat s t hs ht m (by cases m with | zero => exact False.elim (he rfl) | succ z => exact Nat.zero_lt_succ z) c h
  | negSucc n =>
    rw [show (Int.negSucc n:ℤ)=-((n+1:ℕ):ℤ) by omega,zpow_neg,zpow_neg,
      zpow_natCast,zpow_natCast] at h
    have hi := congrArg Inv.inv h
    simp only [mul_inv_rev,inv_inv] at hi
    rw [←mul_assoc] at hi
    exact power_compare_nat s t hs ht (n+1) (Nat.zero_lt_succ _) c hi

def rSpelling : List BrittonSpelling.Segment := [(true,0),(true,-5),(false,5)]
def xySpelling (k : ℤ) : List BrittonSpelling.Segment := [(true,k)]

theorem r_cyclic : BrittonSpelling.cyclicOK rSpelling=true ∧ BrittonSpelling.eval rSpelling=r := by
  constructor
  · decide +kernel
  · rw [r_word]
    simp only [rSpelling,BrittonSpelling.eval,BrittonSpelling.factor,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,ite_true,Bool.false_eq_true,ite_false,zpow_zero,mul_one]
    group

theorem xy_cyclic (k : ℤ) :
    BrittonSpelling.cyclicOK (xySpelling k)=true ∧ BrittonSpelling.eval (xySpelling k)=xY k := by
  constructor
  · simp [BrittonSpelling.cyclicOK,xySpelling,BrittonSpelling.allowed]
  · simp [BrittonSpelling.eval,xySpelling,BrittonSpelling.factor]

theorem r_power_not_conj_xy (k e : ℤ) (he : e≠0) (c : fQuot) :
    r^e≠c*(xY k)^e*c⁻¹ := by
  intro hit
  have h : (BrittonSpelling.eval rSpelling)^e =
      c*(BrittonSpelling.eval (xySpelling k))^e*c⁻¹ := by
    rwa [r_cyclic.2,(xy_cyclic k).2]
  have no := cyclic_power_compare rSpelling (xySpelling k) r_cyclic.1 (xy_cyclic k).1 e he c h
  exact (by decide : (3:ℕ)≠1) no
end
open Lean in
run_cmd do
  for d in [``cyclic_power_compare,``r_cyclic,``xy_cyclic,``r_power_not_conj_xy] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.WeightedExit.HNNBinding
