import AK3SSevenCurvHotThreePackedRoster

namespace AK3.SSeven.Curvature

def pairBase (a : Nat) := 2*(a/2)

theorem pairBase_le (a b : Nat) (H : a≤flipOrdinal b) : pairBase a≤b := by
  unfold pairBase flipOrdinal at *
  split at H <;> omega

theorem lane14_drop (w base k : Nat) :
    lane14 (w/16384^base) k=lane14 w (base+k) := by
  simp only [lane14,Nat.div_div_eq_div_mul,Nat.pow_add]

def scanSuffix14 (a w : Nat) : List (VC×Int) :=
  scanFirst14 a (208-pairBase a) (pairBase a) (w/16384^(pairBase a))

theorem suffixRoster_mem (w : Nat) (a b : VC) (x : Int)
    (I : a.val≤flipOrdinal b.val) (X : decodeCached w b=some x) (W : 3333<x) :
    (b,x)∈scanSuffix14 a.val w := by
  have d : ((lane14 w b.val:Int)-8192)=x := by
    unfold decodeCached at X
    simp only [lane14_index] at X
    split at X
    · contradiction
    · exact Option.some.inj X
  have L : 11525 < lane14 w b.val := by omega
  let k := b.val-pairBase a.val
  have K : pairBase a.val+k=b.val := Nat.add_sub_of_le (pairBase_le _ _ I)
  have b_lt := b.isLt
  have k_lt : k < 208-pairBase a.val := by omega
  have P := scanFirst14_mem a.val (208-pairBase a.val) (pairBase a.val)
    (w/16384^pairBase a.val) k k_lt (K.symm ▸ b_lt) (K.symm ▸ I)
    (by rw [lane14_drop,K]; exact L)
  simpa only [lane14_drop,K,d,scanSuffix14] using P

end AK3.SSeven.Curvature
