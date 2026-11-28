import AK3SSevenCurvCalAll

namespace AK3.SSeven.Curvature

def digit (a i : Nat) : Nat := a / (65536^i) % 65536

def smallDigits : Nat → Nat → Bool
  | 0,_ => true
  | n+1,a => decide (a%65536<16384) && smallDigits n (a/65536)

theorem digit_next (a i : Nat) : digit (a/65536) i = digit a (i+1) := by
  simp only [digit,Nat.div_div_eq_div_mul,Nat.pow_succ']
  
theorem smallDigits_at (n a i : Nat) (H : smallDigits n a=true) (I : i<n) :
    digit a i<16384 := by
  induction n generalizing a i with
  | zero => omega
  | succ n ih =>
    simp only [smallDigits,Bool.and_eq_true,decide_eq_true_eq] at H
    cases i with
    | zero => simpa [digit] using H.1
    | succ i =>
      rw [←digit_next]
      exact ih _ _ H.2 (by omega)

theorem sum_digit (a b c i : Nat)
    (A : ∀ j ≤ i, digit a j < 16384)
    (B : ∀ j ≤ i, digit b j < 16384)
    (C : ∀ j ≤ i, digit c j < 16384) :
    digit (a+b+c) i = digit a i+digit b i+digit c i := by
  induction i generalizing a b c with
  | zero =>
    have ha : a%65536<16384 := by simpa [digit] using A 0 (by omega)
    have hb : b%65536<16384 := by simpa [digit] using B 0 (by omega)
    have hc : c%65536<16384 := by simpa [digit] using C 0 (by omega)
    simp only [digit,Nat.pow_zero,Nat.div_one]
    omega
  | succ i ih =>
    have E : (a+b+c)/65536 = a/65536 + b/65536 + c/65536 := by
      have ha : a%65536<16384 := by simpa [digit] using A 0 (by omega)
      have hb : b%65536<16384 := by simpa [digit] using B 0 (by omega)
      have hc : c%65536<16384 := by simpa [digit] using C 0 (by omega)
      omega
    simp only [←digit_next]
    rw [E]
    apply ih <;> intro j h <;> rw [digit_next]
    · exact A _ (Nat.succ_le_succ h)
    · exact B _ (Nat.succ_le_succ h)
    · exact C _ (Nat.succ_le_succ h)

/-- The high bit of lane i is a test for whether its digit exceeds 32767. -/
theorem bit_of_digit (a i : Nat) :
    a.testBit (15+16*i) = decide (32768≤digit a i) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have RE : 2^(16*i) = 65536^i := by rw [Nat.pow_mul]
  rw [Nat.pow_add, Nat.mul_comm (2^15),←Nat.div_div_eq_div_mul,RE]
  have d : digit a i / 32768 = (a / 65536^i / 32768) % 2 := by
    simp only [digit, show (65536:Nat)=32768*2 by decide, Nat.mod_mul_right_div_self]
  -- keep the modulus in the definition of digit separate from the powers above
  have z : digit a i < 65536 := Nat.mod_lt _ (by decide)
  have Q : ((a / 65536^i / 2^15)%2=1) ↔ 32768≤digit a i := by
    change ((a / 65536^i / 32768)%2=1) ↔ _
    rw [←d]
    omega
  simp only [Q]

theorem packed_sound (n a b c mask i : Nat)
    (A : smallDigits n a=true) (B : smallDigits n b=true) (C : smallDigits n c=true)
    (I : i<n) (M : mask.testBit (15+16*i)=true)
    (H : (a+b+c) &&& mask=0) :
    digit a i+digit b i+digit c i≤32767 := by
  have d := sum_digit a b c i
    (fun j h=>smallDigits_at n a j A (lt_of_le_of_lt h I))
    (fun j h=>smallDigits_at n b j B (lt_of_le_of_lt h I))
    (fun j h=>smallDigits_at n c j C (lt_of_le_of_lt h I))
  have T := congrArg (fun x : Nat => x.testBit (15+16*i)) H
  change ((a+b+c) &&& mask).testBit (15+16*i) = (0:Nat).testBit (15+16*i) at T
  rw [Nat.testBit_and,M,Bool.and_true,Nat.zero_testBit,bit_of_digit,d,decide_eq_false_iff_not] at T
  omega

end AK3.SSeven.Curvature
