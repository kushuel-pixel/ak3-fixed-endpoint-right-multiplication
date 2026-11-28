import EndpointRowBounds

namespace AK3.SSeven.Endpoint
open Verify.AtomicSemantics FreeGroup
abbrev Bit := ZMod 2

def xp (g : Verify.F) : Bit := (ex g : Bit)
def yp (g : Verify.F) : Bit := (ey g : Bit)

@[simp] theorem bit_cancel : ∀ a b : Bit, a+b+a=b := by decide +kernel

@[simp] theorem xp_mul (g h : Verify.F) : xp (g*h) = xp g + xp h := by simp [xp]
@[simp] theorem yp_mul (g h : Verify.F) : yp (g*h) = yp g + yp h := by simp [yp]
@[simp] theorem xp_inv (g : Verify.F) : xp g⁻¹ = xp g := by simp [xp]
@[simp] theorem yp_inv (g : Verify.F) : yp g⁻¹ = yp g := by simp [yp]

def det4 (p q r s : Bit) := p*s - q*r
def phase4 (p q r s : Bit) := p+q+r+s+q*r

theorem bit_rules : ∀ p q r s : Bit, det4 p q r s = 1 →
    (det4 (p+r) (q+s) r s = 1 ∧ det4 p q (r+p) (s+q) = 1) ∧
    (phase4 (p+r) (q+s) r s = phase4 p q r s + 1 ∧
     phase4 p q (r+p) (s+q) = phase4 p q r s + 1) := by decide +kernel

def pairDet (s : GroupState) : Bit := det4 (xp s.1) (yp s.1) (xp s.2) (yp s.2)
def pairPhase (s : GroupState) : Bit := phase4 (xp s.1) (yp s.1) (xp s.2) (yp s.2)

theorem step_bits (m : Move) (s : GroupState) (H : pairDet s = 1) :
    pairDet (groupStep m s) = 1 ∧
    pairPhase (groupStep m s) = pairPhase s + ((aInc m + bInc m : Nat) : Bit) := by
  rcases s with ⟨g,h⟩
  have R := bit_rules (xp g) (yp g) (xp h) (yp h) H
  cases m <;> simp_all [groupStep, pairDet, pairPhase, aInc, bInc, Verify.X, Verify.Y]

theorem run_phase (ms : List Move) (s : GroupState) (H : pairDet s=1) :
    pairPhase (groupRun ms s) = pairPhase s + ((aCount ms + bCount ms : Nat) : Bit) := by
  induction ms generalizing s with
  | nil => simp [groupRun,aCount,bCount]
  | cons m ms ih =>
    obtain ⟨D,P⟩ := step_bits m s H
    rw [groupRun,ih _ D,P]
    simp only [aCount,bCount,Nat.cast_add]
    ac_rfl

theorem even_count (ms : List Move) (H : groupRun ms fixedStart = fixedEnd) :
    Even (aCount ms + bCount ms) := by
  have I : pairDet fixedStart = 1 := by
    simp only [pairDet,xp,yp,ex_f,ey_f,ex_r,ey_r]
    decide +kernel
  have same : pairPhase fixedEnd = pairPhase fixedStart := by
    simp [pairPhase,phase4,xp,yp,ex_f,ey_f,ex_r,ey_r,ex_a,ey_a,ex_b,ey_b]
  apply ZMod.natCast_eq_zero_iff_even.mp
  have K := run_phase ms _ I
  rw [H,same] at K
  exact (add_left_cancel (K.symm.trans (add_zero _).symm))
end AK3.SSeven.Endpoint
