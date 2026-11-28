import AK3RestartSlotBase0000
import AK3RestartSlotBasePair0384
import AK3RestartSlotBasePair1152
import AK3RestartSlotBasePair1920
import AK3RestartSlotBasePair2688
import AK3RestartSlotBasePair3456
import Mathlib.Data.List.Nodup
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card

namespace AK3.RestartMergerThin
open AK3.RestartSlots

private theorem bindFilter {α : Type} (f : α → Bool) (ls : List α) (off width : Nat)
    {a b : List α} (l : ((ls.drop off).take width).filter f = a)
    (r : (ls.drop (off+width)).filter f = b) :
    (ls.drop off).filter f = a ++ b := by
  have h := congrArg (List.filter f) (List.take_append_drop width (ls.drop off)).symm
  have tail : (((ls.drop off).drop width).filter f) = b := by
    simpa only [List.drop_drop] using r
  exact h.trans (by rw [List.filter_append,l,tail])

private theorem base_scan_exact : allPartitions.filter baseSlotPass = [[0,0,0,1,2,2,2,2],[0,0,0,1,2,3,2,3],[0,0,1,2,1,2,1,2],[0,0,1,2,1,3,1,3],[0,1,0,2,3,4,5,3],[0,1,0,2,3,4,5,6],[0,1,1,0,1,1,2,2],[0,1,1,0,1,1,2,3],[0,1,1,2,3,2,4,3],[0,1,1,2,3,4,5,0],[0,1,2,0,1,2,2,0],[0,1,2,0,1,2,3,4],[0,1,2,3,2,3,4,5],[0,1,2,3,2,4,5,3],[0,1,2,3,2,4,5,6],[0,1,2,3,3,4,0,3],[0,1,2,3,4,1,2,4],[0,1,2,3,4,1,2,5],[0,1,2,3,4,3,5,6],[0,1,2,3,4,5,2,0],[0,1,2,3,4,5,2,6],[0,1,2,3,4,5,5,3],[0,1,2,3,4,5,6,3],[0,1,2,3,4,5,6,4],[0,1,2,3,4,5,6,7]] :=
  bindFilter baseSlotPass allPartitions 0 384 base_0000 (bindFilter baseSlotPass allPartitions 384 384 base_0384 (bindFilter baseSlotPass allPartitions 768 384 base_0768 (bindFilter baseSlotPass allPartitions 1152 384 base_1152 (bindFilter baseSlotPass allPartitions 1536 384 base_1536 (bindFilter baseSlotPass allPartitions 1920 384 base_1920 (bindFilter baseSlotPass allPartitions 2304 384 base_2304 (bindFilter baseSlotPass allPartitions 2688 384 base_2688 (bindFilter baseSlotPass allPartitions 3072 384 base_3072 (bindFilter baseSlotPass allPartitions 3456 384 base_3456 (base_3840))))))))))

def outgoingBand (i : Fin 6) : Fin 8 := ![0,1,3,4,5,6] i
def five : List (List Nat) := [[0,0,0,1,2,2,2,2],[0,0,1,2,1,2,1,2],[0,1,1,0,1,1,2,2],[0,1,1,0,1,1,2,3],[0,1,2,0,1,2,2,0]]

theorem five_or_four_distinct (edge : List Nat)
    (h : edge ∈ allPartitions.filter baseSlotPass) :
    edge ∈ five ∨ ∃ f : Fin 4 → Fin 6,
      Function.Injective (fun i => tag edge (outgoingBand (f i)).val) := by
  rw [base_scan_exact] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · left; decide +kernel
  · right
    refine ⟨![0,2,3,4],?_⟩
    unfold Function.Injective
    decide +kernel
  · left; decide +kernel
  · right
    refine ⟨![0,2,3,4],?_⟩
    unfold Function.Injective
    decide +kernel
  · right
    refine ⟨![0,1,2,3],?_⟩
    unfold Function.Injective
    decide +kernel
  · right
    refine ⟨![0,1,2,3],?_⟩
    unfold Function.Injective
    decide +kernel
  · left; decide +kernel
  · left; decide +kernel
  · right
    refine ⟨![0,1,2,3],?_⟩
    unfold Function.Injective
    decide +kernel
  · right
    refine ⟨![0,1,2,3],?_⟩
    unfold Function.Injective
    decide +kernel
  · left; decide +kernel
  · right
    refine ⟨![0,1,4,5],?_⟩
    unfold Function.Injective
    decide +kernel
  · right
    refine ⟨![0,1,2,3],?_⟩
    unfold Function.Injective
    decide +kernel
  · right
    refine ⟨![0,1,2,3],?_⟩
    unfold Function.Injective
    decide +kernel
  · right
    refine ⟨![0,1,2,3],?_⟩
    unfold Function.Injective
    decide +kernel
  · right
    refine ⟨![0,1,2,4],?_⟩
    unfold Function.Injective
    decide +kernel
  · right
    refine ⟨![0,1,2,3],?_⟩
    unfold Function.Injective
    decide +kernel
  · right
    refine ⟨![0,1,2,3],?_⟩
    unfold Function.Injective
    decide +kernel
  · right
    refine ⟨![0,1,2,3],?_⟩
    unfold Function.Injective
    decide +kernel
  · right
    refine ⟨![0,1,2,3],?_⟩
    unfold Function.Injective
    decide +kernel
  · right
    refine ⟨![0,1,2,3],?_⟩
    unfold Function.Injective
    decide +kernel
  · right
    refine ⟨![0,1,2,3],?_⟩
    unfold Function.Injective
    decide +kernel
  · right
    refine ⟨![0,1,2,3],?_⟩
    unfold Function.Injective
    decide +kernel
  · right
    refine ⟨![0,1,2,3],?_⟩
    unfold Function.Injective
    decide +kernel
  · right
    refine ⟨![0,1,2,3],?_⟩
    unfold Function.Injective
    decide +kernel

open Lean in
run_cmd do
  let used ← Lean.collectAxioms ``five_or_four_distinct
  unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
    throwError m!"Unexpected axioms: {used}"
end AK3.RestartMergerThin
