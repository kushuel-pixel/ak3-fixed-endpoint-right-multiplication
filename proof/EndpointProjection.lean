import AK3SSevenCommonKernel
import EndpointDegrees
import Mathlib.Data.ZMod.Basic

namespace AK3.SSeven.Endpoint
open Verify.AtomicSemantics FreeGroup
set_option maxRecDepth 16000

def aInc : Move → Nat
  | .m2 | .m3 => 1
  | _ => 0

def bInc : Move → Nat
  | .m4 | .m5 => 1
  | _ => 0

def aCount : List Move → Nat
  | [] => 0
  | m :: ms => aInc m + aCount ms

def bCount : List Move → Nat
  | [] => 0
  | m :: ms => bInc m + bCount ms

theorem common_r : commonMap (mk rWord)=1 := by
  apply (QuotientGroup.eq_one_iff _).mpr
  apply Subgroup.subset_normalClosure
  exact Set.mem_insert _ _
theorem common_b : commonMap (mk bWord)=1 := by
  apply (QuotientGroup.eq_one_iff _).mpr
  apply Subgroup.subset_normalClosure
  exact Set.mem_insert_of_mem _ (Set.mem_singleton _)

private theorem yKills : RBNorm ≤ yExp.ker := by
  apply Subgroup.normalClosure_le_normal
  intro g Hg
  change g ∈ ({mk rWord,mk bWord} : Set Verify.F) at Hg
  change ey g = 0
  rcases (Set.mem_insert_iff.mp Hg).imp id Set.mem_singleton_iff.mp with h | h
  · exact (congrArg ey h).trans ey_r
  · exact (congrArg ey h).trans ey_b

def commonY : Common →* Multiplicative Int := QuotientGroup.lift RBNorm yExp yKills

theorem common_f_ne_one : commonMap (mk fWord) ≠ 1 := by
  intro e
  have H : commonY (commonMap (mk fWord)) = 1 := (congrArg commonY e).trans (map_one commonY)
  have K : ey (mk fWord) = 0 := congrArg Multiplicative.toAdd H
  rw [ey_f] at K
  omega

end AK3.SSeven.Endpoint
