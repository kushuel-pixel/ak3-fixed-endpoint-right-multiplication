import EndpointProjection

namespace AK3.SSeven.Endpoint
open Verify.AtomicSemantics FreeGroup

def Signed {G : Type} [Group G] (f g : G) : Prop := IsConj g f ∨ IsConj g f⁻¹

theorem signed_inv {G : Type} [Group G] {f g : G} (H : Signed f g) : Signed f g⁻¹ := by
  unfold Signed at *
  rcases H with h | h
  · right
    obtain ⟨c,h⟩ := isConj_iff.mp h
    exact isConj_iff.mpr ⟨c, by rw [← conj_inv, h]⟩
  · left
    obtain ⟨c,h⟩ := isConj_iff.mp h
    exact isConj_iff.mpr ⟨c, by rw [← conj_inv,h,inv_inv]⟩

@[simp] theorem signed_inv_iff {G : Type} [Group G] {f g : G} :
    Signed f g⁻¹ ↔ Signed f g :=
  ⟨fun h => by simpa only [inv_inv] using signed_inv h, signed_inv⟩

@[simp] theorem signed_conj_iff {G : Type} [Group G] {f g : G} (c : G) :
    Signed f (c*g*c⁻¹) ↔ Signed f g := by
  have H : IsConj g (c*g*c⁻¹) := isConj_iff.mpr ⟨c,rfl⟩
  unfold Signed
  exact or_congr ⟨H.trans,H.symm.trans⟩ ⟨H.trans,H.symm.trans⟩

@[simp] theorem signed_invconj_iff {G : Type} [Group G] {f g : G} (c : G) :
    Signed f (c⁻¹*g*c) ↔ Signed f g := by
  simpa only [inv_inv] using (signed_conj_iff (f:=f) (g:=g) c⁻¹)

def fC := commonMap (mk fWord)

theorem not_signed_one : ¬ Signed fC 1 := by
  have h := common_f_ne_one
  simp [Signed, fC, h, Ne.symm h]

@[simp] theorem invconj_eq_one {G : Type} [Group G] (c g : G) :
    c⁻¹ * g * c = 1 ↔ g = 1 := by
  simpa only [inv_inv] using (conj_eq_one_iff (a:=c⁻¹) (b:=g))

def bGood (s : GroupState) : Nat → Prop
  | 0 => Signed fC (commonMap s.1) ∧ commonMap s.2 = 1
  | 1 => Signed fC (commonMap s.2)
  | 2 => commonMap s.2 = 1 → Signed fC (commonMap s.1)
  | _ => True

theorem bGood_step (m : Move) (s : GroupState) (n : Nat) (H : bGood s n) :
    bGood (groupStep m s) (n + bInc m) := by
  rcases s with ⟨g,h⟩
  rcases n with _ | (_ | (_ | n))
  · cases m <;> simp_all [bInc, bGood, groupStep, Verify.X, Verify.Y]
  · cases m <;> simp_all [bInc, bGood, groupStep, Verify.X, Verify.Y, mul_inv_eq_one]
    · intro eq
      have V : commonMap g = (commonMap h)⁻¹ := by
        calc
          commonMap g = (commonMap h)⁻¹ * (commonMap h * commonMap g) := by simp
          _ = (commonMap h)⁻¹ := by rw [eq, mul_one]
      rw [V]
      exact signed_inv H
    · intro eq
      exact eq ▸ H
  · cases m <;> simp_all [bInc, bGood, groupStep, Verify.X, Verify.Y, mul_inv_eq_one]
  · cases m <;> trivial

def unitInt (x : Int) : Prop := x=1 ∨ x= -1

@[simp] theorem unitInt_neg (x : Int) : unitInt (-x) ↔ unitInt x := by
  unfold unitInt
  omega

@[simp] theorem ex_conj (c g : Verify.F) : ex (c*g*c⁻¹)=ex g := by
  simp only [ex_mul, ex_inv]
  omega

@[simp] theorem ex_invconj (c g : Verify.F) : ex (c⁻¹*g*c)=ex g := by
  simpa only [inv_inv] using ex_conj c⁻¹ g

def aGood (s : GroupState) : Nat → Prop
  | 0 => (ex s.1 = 0 ∧ unitInt (ex s.2)) ∧ Signed fC (commonMap s.1)
  | 1 => unitInt (ex s.1)
  | _ => True

theorem aGood_step (m : Move) (s : GroupState) (n : Nat) (H : aGood s n) :
    aGood (groupStep m s) (n+aInc m) := by
  rcases s with ⟨g,h⟩
  rcases n with _ | (_ | n)
  · cases m <;> simp_all [aInc, aGood, groupStep, Verify.X, Verify.Y]
  · cases m <;> simp_all [aInc, aGood, groupStep, Verify.X, Verify.Y]
  · cases m <;> trivial

theorem aGood_run (ms : List Move) (s : GroupState) (n : Nat) (H : aGood s n) :
    aGood (groupRun ms s) (n+aCount ms) := by
  induction ms generalizing s n with
  | nil => simpa [groupRun, aCount] using H
  | cons m ms ih =>
    simpa only [groupRun,aCount,Nat.add_assoc] using ih _ _ (aGood_step m s n H)

theorem bGood_run (ms : List Move) (s : GroupState) (n : Nat) (H : bGood s n) :
    bGood (groupRun ms s) (n+bCount ms) := by
  induction ms generalizing s n with
  | nil => simpa [groupRun,bCount] using H
  | cons m ms ih =>
    simpa only [groupRun,bCount,Nat.add_assoc] using ih _ _ (bGood_step m s n H)

abbrev fixedStart : GroupState := (mk fWord,mk rWord)
abbrev fixedEnd : GroupState := (mk aWord,mk bWord)

theorem first_two (N : ¬ Signed fC (commonMap (mk aWord))) (ms : List Move) (H : groupRun ms fixedStart = fixedEnd) : 2 ≤ aCount ms := by
  have I : aGood fixedStart 0 := ⟨⟨ex_f,Or.inl ex_r⟩,Or.inl (IsConj.refl _)⟩
  have J := aGood_run ms _ 0 I
  rw [H,Nat.zero_add] at J
  cases E : aCount ms with
  | zero =>
    rw [E] at J
    exact False.elim (N J.2)
  | succ k =>
    cases k with
    | zero =>
      simp [E,aGood,ex_a,unitInt] at J
    | succ k => omega

theorem second_three (N : ¬ Signed fC (commonMap (mk aWord))) (ms : List Move) (H : groupRun ms fixedStart = fixedEnd) : 3 ≤ bCount ms := by
  have I : bGood fixedStart 0 := ⟨Or.inl (IsConj.refl _),common_r⟩
  have J := bGood_run ms _ 0 I
  rw [H,Nat.zero_add] at J
  have O : ¬ Signed fC (commonMap (mk bWord)) := by rw [common_b]; exact not_signed_one
  cases E : bCount ms with
  | zero => exact False.elim (N ((by simpa only [E,bGood] using J : Signed fC (commonMap (mk aWord)) ∧ _) ).1)
  | succ k =>
    cases k with
    | zero => exact False.elim (O (by simpa only [E,bGood] using J))
    | succ k =>
      cases k with
      | zero => exact False.elim (N ((by simpa only [E,bGood] using J : commonMap (mk bWord)=1 → Signed fC (commonMap (mk aWord))) common_b))
      | succ k => omega
end AK3.SSeven.Endpoint
