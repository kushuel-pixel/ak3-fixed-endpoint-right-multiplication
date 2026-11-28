import ActualWeights
import Mathlib.Data.Fin.Rev
namespace AK3.SSeven.Curvature
open scoped BigOperators
set_option maxRecDepth 8500
set_option maxHeartbeats 5000000

def intervalScan (orient : Bool) (n : Nat) : Equiv.Perm (Fin n) :=
  if orient then Equiv.refl _ else Fin.revPerm

theorem rayStart_inner {c : Corner} {n : Nat} (i : Fin n) :
    rayStart (advanceCorner c i.val) 1 =
      (rayStart c n+(intervalScan c.2.2 n i).val)%faceSize c := by
  obtain ⟨f,p,b⟩ := c
  have hi := i.isLt
  fin_cases f <;> cases b <;>
    simp [rayStart,intervalScan,Fin.revPerm,Fin.val_rev,advanceCorner,faceSize,turnPos,relator,relatorRows] <;> omega

def literalDartMass (c : Corner) : Int :=
  (tape c.1).masses[rayStart c 1]?.getD 0

theorem interval_mass_as_dart_sum (c : Corner) (n : Nat) :
    (∑ i : Fin n, literalDartMass (advanceCorner c i.val)) = intervalMass c.1 (rayStart c n) n := by
  let x : Nat → Int := fun j =>
    (tape c.1).masses[(rayStart c n+j)%(tape c.1).masses.size]?.getD 0
  have eq (i : Fin n) : literalDartMass (advanceCorner c i.val) = x ((intervalScan c.2.2 n i).val) := by
    unfold literalDartMass x
    rw [rayStart_inner]
    change (tape c.1).masses[(rayStart c n+↑(intervalScan c.2.2 n i))%faceSize c]?.getD 0 = _
    rw [(literal_face_alignment c.1).1]
    rfl
  calc
    _ = ∑ i : Fin n, x ((intervalScan c.2.2 n i).val) := Finset.sum_congr rfl fun i _=>eq i
    _ = ∑ i : Fin n, x i.val := Equiv.sum_comp (intervalScan c.2.2 n) (fun i : Fin n=>x i.val)
    _ = _ := by
      rw [Fin.sum_univ_eq_sum_range]
      change (∑ i ∈ Finset.range n, x i) = ((List.range n).map x).sum
      rw [←List.sum_toFinset x (show (List.range n).Nodup from List.nodup_range),List.toFinset_range]

theorem MarkedRelativeMap.actual_interval_mass {D : Type} {S : DartPerms D} {R : Retains S}
    (M : MarkedRelativeMap S R) (F : FirstReturns R) (d : KeptDart R) :
    M.leftOf F d + M.rightOf F d =
      ∑ i : Fin (F.len d), literalDartMass (M.read (alongDarts S d.val i.val)) := by
  rw [M.interval_mass_side,← interval_mass_as_dart_sum]
  exact Finset.sum_congr rfl fun i _=>by rw [M.forward_read]

#print axioms MarkedRelativeMap.actual_interval_mass
end AK3.SSeven.Curvature
