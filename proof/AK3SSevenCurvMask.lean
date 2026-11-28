import AK3SSevenCurvDigits

namespace AK3.SSeven.Curvature

theorem bit14_of_digit (a i : Nat) :
    a.testBit (14+16*i) = decide (digit a i / 16384 % 2=1) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have RE : 2^(16*i) = 65536^i := by rw [Nat.pow_mul]
  rw [Nat.pow_add, Nat.mul_comm (2^14),←Nat.div_div_eq_div_mul,RE]
  have d : digit a i / 16384 = (a / 65536^i / 16384) % 4 := by
    simp only [digit, show (65536:Nat)=16384*4 by decide, Nat.mod_mul_right_div_self]
  change decide ((a / 65536^i / 16384)%2=1)=_
  rw [d, Nat.mod_mod_of_dvd _ (by decide : (2:Nat)∣4)]

theorem mask_small (a mask i : Nat)
    (A : a &&& mask=0)
    (H : mask.testBit (14+16*i)=true)
    (I : mask.testBit (15+16*i)=true) :
    digit a i<16384 := by
  have T := congrArg (fun x : Nat=>x.testBit (14+16*i)) A
  change (a &&& mask).testBit (14+16*i)=(0:Nat).testBit (14+16*i) at T
  rw [Nat.testBit_and,H,Bool.and_true,Nat.zero_testBit,bit14_of_digit,decide_eq_false_iff_not] at T
  have J := congrArg (fun x : Nat=>x.testBit (15+16*i)) A
  change (a &&& mask).testBit (15+16*i)=(0:Nat).testBit (15+16*i) at J
  rw [Nat.testBit_and,I,Bool.and_true,Nat.zero_testBit,bit_of_digit,decide_eq_false_iff_not] at J
  omega

theorem packed_sound_local (a b c mask i : Nat)
    (A : ∀ j ≤ i, digit a j<16384)
    (B : ∀ j ≤ i, digit b j<16384)
    (C : ∀ j ≤ i, digit c j<16384)
    (M : mask.testBit (15+16*i)=true)
    (H : (a+b+c) &&& mask=0) :
    digit a i+digit b i+digit c i≤32767 := by
  have d := sum_digit a b c i A B C
  have T := congrArg (fun x : Nat => x.testBit (15+16*i)) H
  change ((a+b+c) &&& mask).testBit (15+16*i)=(0:Nat).testBit (15+16*i) at T
  rw [Nat.testBit_and,M,Bool.and_true,Nat.zero_testBit,bit_of_digit,d,decide_eq_false_iff_not] at T
  omega

theorem scale_unit (u d i : Nat) (D : d<65536) (Q : ∀ j ≤ i, digit u j=1) :
    digit (u*d) i=d := by
  induction i generalizing u with
  | zero =>
    have U : u%65536=1 := by simpa [digit] using Q 0 (by omega)
    simp [digit, Nat.mul_mod u d 65536, U,Nat.mod_eq_of_lt D]
  | succ i ih =>
    have U : u%65536=1 := by simpa [digit] using Q 0 (by omega)
    have P : u=1+65536*(u/65536) := by omega
    have E : u*d=d+65536*((u/65536)*d) := by
      conv_lhs => rw [P]
      ring
    have X : (u*d)/65536 = (u/65536)*d := by
      rw [E,Nat.add_mul_div_left _ _ (by decide : 0<65536),Nat.div_eq_of_lt D,zero_add]
    rw [←digit_next,X]
    exact ih _ (fun j h=>by rw [digit_next]; exact Q (j+1) (Nat.succ_le_succ h))
end AK3.SSeven.Curvature
