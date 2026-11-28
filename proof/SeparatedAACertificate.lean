import PairedAAFivePoint
import Mathlib.Tactic.Ring

namespace AK3.SeparatedAACertificate

open AK3.SSeven
open AK3.PairedAAFivePoint (Cover Point Perm phi count count_mul count_inv
  count_conj uniqueFixed uniqueFixed_inv uniqueFixed_conj endpoints_right)
set_option maxRecDepth 16000

def measure (g : Cover) (p : Point) : ℤ :=
  count g p 0 + 5 * count g p 1 + 25 * count g p 2 +
    125 * count g p 3 + 625 * count g p 4

theorem measure_mul (g h : Cover) (p : Point) :
    measure (g * h) p = measure g p + measure h (g.right.symm p) := by
  simp only [measure, count_mul, Pi.add_apply]
  ring

theorem measure_inv (g : Cover) (p : Point) :
    measure g⁻¹ p = -measure g (g.right p) := by
  simp only [measure, count_inv, Pi.neg_apply]
  ring

theorem measure_conj_pure (c g : Cover) (P : g.right = 1) (p : Point) :
    measure (c * g * c⁻¹) p = measure g (c.right.symm p) := by
  simp only [measure, count_conj c g P]

theorem measure_conj_fixed (c g : Cover) (p : Point) (P : g.right p = p) :
    measure (c * g * c⁻¹) (c.right p) = measure g p := by
  rw [measure_mul, measure_mul, measure_inv, Equiv.symm_apply_apply]
  have I := (congrArg g.right.symm P).symm.trans (g.right.symm_apply_apply p)
  change measure c (c.right p) + measure g p +
      -measure c (c.right (g.right.symm (c.right.symm (c.right p)))) = measure g p
  rw [Equiv.symm_apply_apply, I]
  ring

def sums (L R : List ℤ) : List ℤ := L.flatMap fun a => R.map (a + ·)

theorem mem_sums {L R : List ℤ} {z : ℤ} :
    z ∈ sums L R ↔ ∃ a ∈ L, ∃ b ∈ R, a + b = z := by
  simp [sums, eq_comm]

def symmetric (L : List ℤ) : Prop := ∀ z ∈ L, -z ∈ L

def pm (L : List ℤ) : List ℤ := L ++ L.map Neg.neg

theorem pm_symmetric (L : List ℤ) : symmetric (pm L) := by
  intro z H
  rcases List.mem_append.mp H with H | H
  · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨z, H, rfl⟩))
  · obtain ⟨v, V, E⟩ := List.mem_map.mp H
    subst z
    exact List.mem_append.mpr (Or.inl (by simpa only [neg_neg] using V))

theorem sums_symmetric {L R : List ℤ} (HL : symmetric L) (HR : symmetric R) :
    symmetric (sums L R) := by
  intro z H
  obtain ⟨a, A, b, B, rfl⟩ := mem_sums.mp H
  exact mem_sums.mpr ⟨-a, HL _ A, -b, HR _ B, by ring⟩

def reach (L : List ℤ) (r : ℤ) : Nat → List ℤ
  | 0 => pm [r]
  | n + 1 => sums (reach L r n) L

theorem reach_symmetric (L : List ℤ) (r : ℤ) (H : symmetric L) (n : Nat) :
    symmetric (reach L r n) := by
  induction n with
  | zero => exact pm_symmetric _
  | succ n ih => exact sums_symmetric ih H

def boundary (L : List ℤ) (r : ℤ) (n : Nat) : List ℤ := sums (reach L r n) L

def startValues : List ℤ := pm [24, 600, -620, 120, -124]
def endValues : List ℤ := pm [1696, -4768, -444, -296, 3812]

theorem no_join : ∀ l r : Fin 3, l.val + r.val ≤ 2 →
    ∀ z ∈ boundary startValues 1 l.val, z ∉ boundary endValues 697 r.val := by
  decide +kernel

private theorem sample_f : ∀ p : Point, measure (phi (FreeGroup.mk fWord)) p ∈ startValues := by
  decide +kernel
private theorem sample_a : ∀ p : Point, measure (phi (FreeGroup.mk aWord)) p ∈ endValues := by
  intro p
  fin_cases p <;> decide +kernel
private theorem sample_r : measure (phi (FreeGroup.mk rWord)) 0 = 1 := by
  decide +kernel
private theorem sample_b : measure (phi (FreeGroup.mk bWord)) 0 = 697 := by
  decide +kernel
set_option maxHeartbeats 2000000 in
private theorem sample_b_right : ∀ p : Point, (phi (FreeGroup.mk bWord)).right p = 2 * p := by
  intro p
  fin_cases p <;> decide +kernel

theorem endpoint_samples :
    (∀ p : Point, measure (phi (FreeGroup.mk fWord)) p ∈ startValues) ∧
    (∀ p : Point, measure (phi (FreeGroup.mk aWord)) p ∈ endValues) ∧
    measure (phi (FreeGroup.mk rWord)) 0 = 1 ∧
    measure (phi (FreeGroup.mk bWord)) 0 = 697 ∧
    (∀ p : Point, (phi (FreeGroup.mk bWord)).right p = 2 * p) :=
  ⟨sample_f, sample_a, sample_r, sample_b, sample_b_right⟩

end AK3.SeparatedAACertificate
