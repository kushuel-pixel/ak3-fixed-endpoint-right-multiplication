import AK3SSevenCurvHotThreeLocal

namespace AK3.SSeven.Curvature

def lane14 (w k : Nat) : Nat := w / (16384^k) % 16384

theorem lane14_index (w k : Nat) : ((w >>> (14*k)) &&& 16383) = lane14 w k := by
  unfold lane14
  rw [Nat.shiftRight_eq_div_pow,show 2^(14*k)=16384^k by rw [Nat.pow_mul]]
  exact Nat.and_two_pow_sub_one_eq_mod _ 14

theorem lane14_next (w k : Nat) : lane14 (w/16384) k=lane14 w (k+1) := by
  simp only [lane14,Nat.div_div_eq_div_mul,Nat.pow_succ']

def flipOrdinal (j : Nat) : Nat := if j%2=0 then j+1 else j-1

def scanFirst14 (a : Nat) : Nat→Nat→Nat→List (VC×Int)
  | 0,_,_ => []
  | n+1,j,w =>
    let d := w%16384
    let tail := scanFirst14 a n (j+1) (w/16384)
    if a≤flipOrdinal j ∧ 11525<d then
      (Fin.ofNat 208 j,(d:Int)-8192)::tail
    else tail

theorem scanFirst14_mem (a n j w k : Nat)
    (low : k<n) (B : j+k<208) (I : a ≤ flipOrdinal (j+k)) (W : 11525 < lane14 w k) :
    (⟨j+k,B⟩,(lane14 w k:Int)-8192)∈scanFirst14 a n j w := by
  induction n generalizing j w k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero =>
      simp only [Nat.add_zero] at I B ⊢
      simp only [lane14,Nat.pow_zero,Nat.div_one] at W
      have C : (Fin.ofNat 208 j : VC)=⟨j,B⟩ := by apply Fin.ext; exact Nat.mod_eq_of_lt B
      simp only [scanFirst14,ite_eq_left (And.intro I W),lane14,Nat.pow_zero,Nat.div_one,C,List.mem_cons, true_or]
    | succ k =>
      have E : j+k.succ=(j+1)+k := by omega
      have B' : (j+1)+k<208 := E ▸ B
      have I' : a≤flipOrdinal ((j+1)+k) := E ▸ I
      have T := ih (j+1) (w/16384) k (by omega) B' I'
        ((lane14_next w k).symm ▸ W)
      have T' : (⟨j+k.succ,B⟩,(lane14 w k.succ:Int)-8192)∈scanFirst14 a n (j+1) (w/16384) := by
        simpa only [←E,lane14_next] using T
      by_cases q : a≤flipOrdinal j ∧ 11525<w%16384
      · simp only [scanFirst14,ite_eq_left q,List.mem_cons]
        exact Or.inr T'
      · simpa only [scanFirst14,ite_eq_right q] using T'

theorem packedRoster_mem (w : Nat) (a b : VC) (x : Int)
    (I : a.val≤flipOrdinal b.val) (X : decodeCached w b=some x) (W : 3333<x) :
    (b,x)∈scanFirst14 a.val 208 0 w := by
  have d : ((lane14 w b.val:Int)-8192)=x := by
    unfold decodeCached at X
    simp only [lane14_index] at X
    split at X
    · contradiction
    · exact Option.some.inj X
  have L : 11525 < lane14 w b.val := by omega
  have Q := scanFirst14_mem a.val 208 0 w b.val b.isLt (by simpa only [Nat.zero_add] using b.isLt) (by simpa only [Nat.zero_add] using I) L
  simpa only [Nat.zero_add,d] using Q

end AK3.SSeven.Curvature
