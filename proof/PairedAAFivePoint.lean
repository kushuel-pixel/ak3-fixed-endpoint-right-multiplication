import EndpointRowBounds
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Data.ZMod.Basic

/-! Five-point coefficient check for the paired-AA obstruction. -/

namespace AK3.PairedAAFivePoint

open AK3.SSeven
open scoped commutatorElement
set_option maxRecDepth 16000

abbrev Point := ZMod 5
abbrev Perm := Equiv.Perm Point
abbrev Counts := Multiplicative (Point → Point → ℤ)

def permX : Perm where
  toFun p := 2 * p
  invFun p := 3 * p
  left_inv p := by
    change 3 * (2 * p) = p
    rw [← mul_assoc, show (3 * 2 : Point) = 1 by decide, one_mul]
  right_inv p := by
    change 2 * (3 * p) = p
    rw [← mul_assoc, show (2 * 3 : Point) = 1 by decide, one_mul]

def permY : Perm where
  toFun p := p + 1
  invFun p := p - 1
  left_inv _ := add_sub_cancel_right ..
  right_inv _ := sub_add_cancel ..

def shift : Perm →* MulAut Counts where
  toFun g :=
    { toFun := fun M => Multiplicative.ofAdd (fun p => M.toAdd (g.symm p))
      invFun := fun M => Multiplicative.ofAdd (fun p => M.toAdd (g p))
      left_inv := by intro M; change (fun p => M.toAdd (g.symm (g p))) = M.toAdd; simp
      right_inv := by intro M; change (fun p => M.toAdd (g (g.symm p))) = M.toAdd; simp
      map_mul' := by intros; rfl }
  map_one' := MulEquiv.ext fun _ => rfl
  map_mul' _ _ := MulEquiv.ext fun _ => rfl

abbrev Cover := Counts ⋊[shift] Perm

def phi : Verify.F →* Cover :=
  FreeGroup.lift fun i =>
    if i = 0 then ⟨Multiplicative.ofAdd (fun p j => if p = j then 1 else 0), permX⟩
    else ⟨1, permY⟩

def count (g : Cover) (p : Point) : Point → ℤ := g.left.toAdd p

theorem count_mul (g h : Cover) (p : Point) :
    count (g * h) p = count g p + count h (g.right.symm p) := rfl

theorem count_inv (g : Cover) (p : Point) :
    count g⁻¹ p = -count g (g.right p) := rfl

private abbrev f := phi (FreeGroup.mk fWord)
private abbrev a := phi (FreeGroup.mk aWord)
private abbrev r := phi (FreeGroup.mk rWord)

def uniqueFixed (g : Perm) : Prop :=
  ∃ p : Point, g p = p ∧ ∀ s : Point, g s = s → s = p

theorem endpoints_right :
    (∀ p : Point, f.right p = p) ∧ (∀ p : Point, a.right p = p) ∧
    (∀ p : Point, r.right p = 2 * p) := by
  decide +kernel

theorem counts_disjoint :
    ∀ z p : Point, ∃ j : Point, count a z j ≠ count f p j := by
  decide +kernel

theorem r_uniqueFixed : uniqueFixed r.right := by
  use 0
  constructor
  · exact (endpoints_right.2.2 0).trans (mul_zero _)
  · intro s H
    rw [endpoints_right.2.2 s] at H
    exact (show ∀ t : Point, 2 * t = t → t = 0 by decide +kernel) s H

theorem count_conj (g w : Cover) (W : w.right = 1) (p : Point) :
    count (g * w * g⁻¹) p = count w (g.right.symm p) := by
  rw [count_mul, count_mul, count_inv]
  simp [W]

private def fixing (p : Point) : Subgroup Cover where
  carrier := {g | g.right p = p}
  mul_mem' := by
    intro g h hg hh
    change g.right p = p at hg
    change h.right p = p at hh
    change g.right (h.right p) = p
    rw [hh, hg]
  one_mem' := rfl
  inv_mem' := by
    intro g hg
    change g.right p = p at hg
    change g.right.symm p = p
    exact (congrArg g.right.symm hg).symm.trans (g.right.symm_apply_apply p)

private def evaluateCount (p : Point) : fixing p →* Multiplicative (Point → ℤ) where
  toFun g := Multiplicative.ofAdd (count g.1 p)
  map_one' := rfl
  map_mul' g h := by
    change count (g.1 * h.1) p = count g.1 p + count h.1 p
    have G : g.1.right p = p := g.2
    have I := (congrArg g.1.right.symm G).symm.trans (g.1.right.symm_apply_apply p)
    rw [count_mul, I]

theorem count_comm (q h : Cover) (p : Point)
    (Q : q.right p = p) (H : h.right p = p) : count ⁅q,h⁆ p = 0 := by
  let q' : fixing p := ⟨q, Q⟩
  let h' : fixing p := ⟨h, H⟩
  change evaluateCount p ⁅q',h'⁆ = 1
  rw [map_commutatorElement]
  exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)

theorem obstruction (q h d u : Cover) (Q : uniqueFixed q.right)
    (E : f⁻¹ * (d * a * d⁻¹) = u * ⁅q,h⁆ * u⁻¹) : False := by
  have F : f.right = 1 := Equiv.ext endpoints_right.1
  have A : a.right = 1 := Equiv.ext endpoints_right.2.1
  let proj : Cover →* Perm := SemidirectProduct.rightHom
  have K : ⁅q.right,h.right⁆ = 1 := by
    have R := congrArg proj E
    simp [proj, F, A, commutatorElement_def] at R ⊢
    calc
      _ = u.right⁻¹ * (u.right * (q.right * h.right * q.right⁻¹ * h.right⁻¹) *
          u.right⁻¹) * u.right := by group
      _ = 1 := by rw [← R]; group
  have R : (⁅q,h⁆ : Cover).right = 1 := by
    simpa only [commutatorElement_def, SemidirectProduct.mul_right,
      SemidirectProduct.inv_right] using K
  obtain ⟨p, Qp, only⟩ := Q
  have Hp : h.right p = p := by
    apply only
    change (q.right * h.right) p = h.right p
    rw [commutatorElement_eq_one_iff_mul_comm.mp K]
    change h.right (q.right p) = h.right p
    rw [Qp]
  let s := u.right p
  have C := congrArg (fun w : Cover => count w s) E
  change count (f⁻¹ * (d * a * d⁻¹)) s = count (u * ⁅q,h⁆ * u⁻¹) s at C
  rw [count_conj _ _ R, count_mul, count_inv, count_conj _ _ A] at C
  change -count f (f.right s) + count a (d.right.symm (f.right s)) =
    count ⁅q,h⁆ (u.right.symm (u.right p)) at C
  rw [endpoints_right.1 s, Equiv.symm_apply_apply, count_comm _ _ _ Qp Hp] at C
  have D := neg_add_eq_zero.mp C
  obtain ⟨j, J⟩ := counts_disjoint (d.right.symm s) s
  exact J (congrFun D.symm j)

theorem uniqueFixed_inv (g : Perm) (G : uniqueFixed g) : uniqueFixed g⁻¹ := by
  obtain ⟨p, P, only⟩ := G
  refine ⟨p, ?_, ?_⟩
  · exact (congrArg g.symm P).symm.trans (g.symm_apply_apply p)
  · intro s H
    exact only s ((congrArg g H).symm.trans (g.apply_symm_apply s))

theorem uniqueFixed_conj (h g : Perm) (G : uniqueFixed g) :
    uniqueFixed (h * g * h⁻¹) := by
  obtain ⟨p, P, only⟩ := G
  refine ⟨h p, ?_, ?_⟩
  · change h (g (h.symm (h p))) = h p
    rw [Equiv.symm_apply_apply, P]
  · intro s H
    change h (g (h.symm s)) = s at H
    have J : g (h.symm s) = h.symm s := by
      simpa only [Equiv.symm_apply_apply] using congrArg h.symm H
    rw [← only (h.symm s) J, Equiv.apply_symm_apply]

theorem obstruction_free (q h d u : Verify.F) (Q : uniqueFixed (phi q).right)
    (E : (FreeGroup.mk fWord)⁻¹ * (d * FreeGroup.mk aWord * d⁻¹) =
      u * ⁅q,h⁆ * u⁻¹) : False := by
  have image : f⁻¹ * (phi d * a * (phi d)⁻¹) =
      phi u * ⁅phi q, phi h⁆ * (phi u)⁻¹ := by
    calc
      _ = phi ((FreeGroup.mk fWord)⁻¹ * (d * FreeGroup.mk aWord * d⁻¹)) := by
        rw [map_mul, map_inv, map_mul, map_mul, map_inv]
      _ = phi (u * ⁅q,h⁆ * u⁻¹) := congrArg (fun w : Verify.F => phi w) E
      _ = _ := by rw [map_mul, map_mul, map_commutatorElement, map_inv]
  exact obstruction (phi q) (phi h) (phi d) (phi u) Q image

end AK3.PairedAAFivePoint
