import ChosenEulerAfterSuppression
import Mathlib.GroupTheory.Perm.Cycle.Factors

namespace AK3.SSeven.FreeCap.RawChart
open Equiv SewnCount
open Curvature hiding tape
open scoped Classical
variable {D : Type} [Finite D]

noncomputable def rowLength (v : Perm D) (a : D) : Nat := orderOf (@Perm.cycleOf D v (Classical.decRel _) a)

theorem orbit_len_pos (v : Perm D) (a : D) : 0<rowLength v a :=
  orderOf_pos (v.cycleOf a)

noncomputable def pointClass (v : Perm D) : D → Orbits v := Quotient.mk _

noncomputable def orbitCoords (v : Perm D) (a : D) :
    Fin (rowLength v a) ≃ {b : D // pointClass v b=pointClass v a} :=
  Equiv.ofBijective (fun k => ⟨(v ^ k.val) a,Quotient.sound
    (show v.SameCycle a ((v ^ k.val) a) from ⟨k.val,by rw [zpow_natCast]⟩).symm⟩) (by
      constructor
      · intro i j H
        have q : (v ^ i.val) a = (v ^ j.val) a := congrArg Subtype.val H
        by_cases fix : v a=a
        · have L : rowLength v a=1 := by
            unfold rowLength
            rw [(Perm.cycleOf_eq_one_iff v).mpr fix,orderOf_one]
          exact Fin.ext (by have hi := i.isLt; have hj := j.isLt; omega)
        · let c := v.cycleOf a
          have cy : c.IsCycle := Perm.isCycle_cycleOf v fix
          have nc : c a≠a := by
            change v.cycleOf a a≠a
            rwa [Perm.SameCycle.rfl.cycleOf_apply]
          have notlt (m n : Nat) (hn : n < rowLength v a)
              (eq : (v^m) a=(v^n) a) : ¬m<n := by
            intro lt
            have back : (v^(n-m)) a=a := by
              apply (v^m).injective
              rw [←Perm.mul_apply,←pow_add,show m+(n-m)=n by omega]
              exact eq.symm
            have cback : (c^(n-m)) a=a := by
              change (v.cycleOf a ^ (n-m)) a=a
              rw [Perm.cycleOf_pow_apply_self]
              exact back
            have dvd : rowLength v a ∣ n-m :=
              orderOf_dvd_iff_pow_eq_one.mpr ((cy.pow_eq_one_iff' nc).mpr cback)
            have y := Nat.le_of_dvd (show 0<n-m by omega) dvd
            omega
          apply Fin.ext
          exact Nat.le_antisymm (Nat.le_of_not_gt (notlt j.val i.val i.isLt q.symm))
            (Nat.le_of_not_gt (notlt i.val j.val j.isLt q))
      · intro d
        have h : v.SameCycle a d.val := (Quotient.exact d.property).symm
        obtain ⟨k,_,e⟩ := h.exists_pow_eq'
        let j : Fin (rowLength v a) := ⟨k%(rowLength v a),Nat.mod_lt _ (orbit_len_pos v a)⟩
        exact ⟨j,Subtype.ext ((Perm.pow_mod_orderOf_cycleOf_apply v k a).trans e)⟩)

theorem orbitCoords_next (v : Perm D) (a : D) (i : Fin (rowLength v a)) :
    (orbitCoords v a (rayNext i)).val=v (orbitCoords v a i).val := by
  change (v ^ ((i.val+1)%(rowLength v a))) a=v ((v^i.val) a)
  unfold rowLength
  rw [Perm.pow_mod_orderOf_cycleOf_apply,pow_succ',Perm.mul_apply]

theorem orbitCoords_card (v : Perm D) (a : D) :
    Nat.card {b : D // pointClass v b=pointClass v a}=rowLength v a := by
  rw [←Nat.card_congr (orbitCoords v a),Nat.card_fin]

#print axioms orbitCoords_next
#print axioms orbitCoords_card
end AK3.SSeven.FreeCap.RawChart
