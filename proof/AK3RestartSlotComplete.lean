import AK3RestartSlotBase0000
import AK3RestartSlotTurn12
import AK3RestartSlotBasePair0384
import AK3RestartSlotBasePair1152
import AK3RestartSlotBasePair1920
import AK3RestartSlotBasePair2688
import AK3RestartSlotBasePair3456
import AK3RestartSlotTurnGroup0
import AK3RestartSlotTurnGroup4
import AK3RestartSlotTurnGroup8
import AK3RestartSlotRational
import Mathlib.Data.List.Nodup

namespace AK3.RestartSlots

private theorem enumRgs_no_dup (n m : Nat) : (enumRgs n m).Nodup := by
  induction n generalizing m with
  | zero => simp [enumRgs]
  | succ n ih =>
    unfold enumRgs
    refine List.nodup_flatMap.mpr ⟨?_,?_⟩
    · intro a _
      exact (ih _).map (fun _ _ h => (List.cons.inj h).2)
    · have hn : (List.range (m+1)).Pairwise (fun a b => a ≠ b) := List.nodup_range
      refine hn.imp ?_
      intro a b hab
      refine List.disjoint_left.mpr ?_
      intro l h₁ h₂
      obtain ⟨x,_,hx⟩ := List.mem_map.mp h₁
      obtain ⟨y,_,hy⟩ := List.mem_map.mp h₂
      exact hab (List.cons.inj (hx.trans hy.symm)).1

theorem allPartitions_nodup : allPartitions.Nodup := enumRgs_no_dup 8 0

private theorem bindFilter {α : Type} (f : α → Bool) (ls : List α) (off width : Nat)
    {a b : List α} (l : ((ls.drop off).take width).filter f = a)
    (r : (ls.drop (off+width)).filter f = b) :
    (ls.drop off).filter f = a ++ b := by
  have h := congrArg (List.filter f) (List.take_append_drop width (ls.drop off)).symm
  have tail : (((ls.drop off).drop width).filter f) = b := by
    simpa only [List.drop_drop] using r
  exact h.trans (by rw [List.filter_append,l,tail])

theorem base_scan_exact : allPartitions.filter baseSlotPass = [[0,0,0,1,2,2,2,2],[0,0,0,1,2,3,2,3],[0,0,1,2,1,2,1,2],[0,0,1,2,1,3,1,3],[0,1,0,2,3,4,5,3],[0,1,0,2,3,4,5,6],[0,1,1,0,1,1,2,2],[0,1,1,0,1,1,2,3],[0,1,1,2,3,2,4,3],[0,1,1,2,3,4,5,0],[0,1,2,0,1,2,2,0],[0,1,2,0,1,2,3,4],[0,1,2,3,2,3,4,5],[0,1,2,3,2,4,5,3],[0,1,2,3,2,4,5,6],[0,1,2,3,3,4,0,3],[0,1,2,3,4,1,2,4],[0,1,2,3,4,1,2,5],[0,1,2,3,4,3,5,6],[0,1,2,3,4,5,2,0],[0,1,2,3,4,5,2,6],[0,1,2,3,4,5,5,3],[0,1,2,3,4,5,6,3],[0,1,2,3,4,5,6,4],[0,1,2,3,4,5,6,7]] :=
  bindFilter baseSlotPass allPartitions 0 384 base_0000 (bindFilter baseSlotPass allPartitions 384 384 base_0384 (bindFilter baseSlotPass allPartitions 768 384 base_0768 (bindFilter baseSlotPass allPartitions 1152 384 base_1152 (bindFilter baseSlotPass allPartitions 1536 384 base_1536 (bindFilter baseSlotPass allPartitions 1920 384 base_1920 (bindFilter baseSlotPass allPartitions 2304 384 base_2304 (bindFilter baseSlotPass allPartitions 2688 384 base_2688 (bindFilter baseSlotPass allPartitions 3072 384 base_3072 (bindFilter baseSlotPass allPartitions 3456 384 base_3456 (base_3840))))))))))

theorem base_scan_count : (allPartitions.filter baseSlotPass).length = 25 := by
  rw [base_scan_exact]; decide +kernel

private theorem bindTurn {a b : List (List Nat)} {x y : List SlotKey}
    (h₁ : a.flatMap turnKeys31 = x) (h₂ : b.flatMap turnKeys31 = y) :
    (a ++ b).flatMap turnKeys31 = x ++ y := by rw [List.flatMap_append,h₁,h₂]

def candidateKeys31 : List SlotKey := (allPartitions.filter baseSlotPass).flatMap turnKeys31

private def expected31 : List SlotKey :=
  [
    ([0,0,0,1,2,2,2,2],1,2,0),
    ([0,0,0,1,2,2,2,2],2,0,1),
    ([0,0,1,2,1,2,1,2],1,1,2),
    ([0,0,1,2,1,2,1,2],2,2,0),
    ([0,0,1,2,1,3,1,3],2,3,0),
    ([0,1,0,2,3,4,5,3],0,5,3),
    ([0,1,0,2,3,4,5,3],5,0,2),
    ([0,1,0,2,3,4,5,6],0,1,3),
    ([0,1,0,2,3,4,5,6],0,5,3),
    ([0,1,0,2,3,4,5,6],1,3,5),
    ([0,1,0,2,3,4,5,6],5,0,2),
    ([0,1,1,0,1,1,2,2],0,2,1),
    ([0,1,1,0,1,1,2,2],2,1,0),
    ([0,1,1,2,3,4,5,0],0,5,3),
    ([0,1,2,0,1,2,2,0],0,0,1),
    ([0,1,2,0,1,2,2,0],2,2,0),
    ([0,1,2,0,1,2,3,4],2,3,4),
    ([0,1,2,0,1,2,3,4],3,2,0),
    ([0,1,2,3,2,3,4,5],2,4,5),
    ([0,1,2,3,2,3,4,5],4,2,3),
    ([0,1,2,3,2,4,5,3],1,0,5),
    ([0,1,2,3,2,4,5,6],0,1,2),
    ([0,1,2,3,2,4,5,6],0,5,2),
    ([0,1,2,3,2,4,5,6],3,6,1),
    ([0,1,2,3,2,4,5,6],5,2,3),
    ([0,1,2,3,3,4,0,3],1,4,0),
    ([0,1,2,3,4,1,2,4],3,4,1),
    ([0,1,2,3,4,1,2,5],3,5,1),
    ([0,1,2,3,4,1,2,5],5,1,0),
    ([0,1,2,3,4,3,5,6],2,3,0),
    ([0,1,2,3,4,3,5,6],2,5,6),
    ([0,1,2,3,4,3,5,6],5,2,3),
    ([0,1,2,3,4,5,2,0],0,3,4),
    ([0,1,2,3,4,5,2,0],3,0,1),
    ([0,1,2,3,4,5,2,6],0,3,4),
    ([0,1,2,3,4,5,2,6],3,6,1),
    ([0,1,2,3,4,5,2,6],6,1,5),
    ([0,1,2,3,4,5,5,3],1,4,5),
    ([0,1,2,3,4,5,6,3],0,1,4),
    ([0,1,2,3,4,5,6,3],1,0,6),
    ([0,1,2,3,4,5,6,4],0,3,4),
    ([0,1,2,3,4,5,6,4],2,3,5),
    ([0,1,2,3,4,5,6,4],3,4,1),
    ([0,1,2,3,4,5,6,4],5,1,2),
    ([0,1,2,3,4,5,6,4],5,6,2),
    ([0,1,2,3,4,5,6,7],0,1,4),
    ([0,1,2,3,4,5,6,7],0,3,4),
    ([0,1,2,3,4,5,6,7],0,6,4),
    ([0,1,2,3,4,5,6,7],1,4,6),
    ([0,1,2,3,4,5,6,7],2,3,5),
    ([0,1,2,3,4,5,6,7],2,4,7),
    ([0,1,2,3,4,5,6,7],2,5,0),
    ([0,1,2,3,4,5,6,7],2,6,7),
    ([0,1,2,3,4,5,6,7],3,7,1),
    ([0,1,2,3,4,5,6,7],5,3,7),
    ([0,1,2,3,4,5,6,7],5,6,2),
    ([0,1,2,3,4,5,6,7],5,6,7),
    ([0,1,2,3,4,5,6,7],6,2,3),
    ([0,1,2,3,4,5,6,7],7,5,0)
  ]

private theorem expected_matches_cp020 : expected31 = inspected.map caseKey := by decide +kernel

theorem candidateKeys31_exact : candidateKeys31 = inspected.map caseKey := by
  unfold candidateKeys31
  rw [base_scan_exact]
  have h : ([[0,0,0,1,2,2,2,2],[0,0,0,1,2,3,2,3],[0,0,1,2,1,2,1,2],[0,0,1,2,1,3,1,3],[0,1,0,2,3,4,5,3],[0,1,0,2,3,4,5,6],[0,1,1,0,1,1,2,2],[0,1,1,0,1,1,2,3],[0,1,1,2,3,2,4,3],[0,1,1,2,3,4,5,0],[0,1,2,0,1,2,2,0],[0,1,2,0,1,2,3,4],[0,1,2,3,2,3,4,5],[0,1,2,3,2,4,5,3],[0,1,2,3,2,4,5,6],[0,1,2,3,3,4,0,3],[0,1,2,3,4,1,2,4],[0,1,2,3,4,1,2,5],[0,1,2,3,4,3,5,6],[0,1,2,3,4,5,2,0],[0,1,2,3,4,5,2,6],[0,1,2,3,4,5,5,3],[0,1,2,3,4,5,6,3],[0,1,2,3,4,5,6,4],[0,1,2,3,4,5,6,7]] : List (List Nat)).flatMap turnKeys31 = expected31 :=
    bindTurn turns_0 (bindTurn turns_1 (bindTurn turns_2 (bindTurn turns_3 (bindTurn turns_4 (bindTurn turns_5 (bindTurn turns_6 (bindTurn turns_7 (bindTurn turns_8 (bindTurn turns_9 (bindTurn turns_10 (bindTurn turns_11 (turns_12))))))))))))
  exact h.trans expected_matches_cp020

theorem candidateKeys31_count : candidateKeys31.length = 59 := by
  rw [candidateKeys31_exact,List.length_map]
  exact inspected_count.1

theorem candidateKeys31_nodup : candidateKeys31.Nodup := by
  rw [candidateKeys31_exact]
  exact inspected_count.2

/-- Exclusion for every modeled candidate passing the verified finite necessary checker.
Justifying those Boolean tests for a geometry is separate. -/
theorem checker_cannot_span31 {edge : List Nat} {i j h : Nat}
    (l : edge.length = 8) (canon : Rgs 0 edge)
    (hi : i ∈ representativeBands edge) (hj : j ∈ representativeBands edge)
    (hh : h ∈ representativeBands edge) (hn₁ : h ≠ i) (hn₂ : h ≠ j)
    (hb : baseSlotPass edge = true)
    (ht : turnSlotPass (representativeBands edge) (foldedBands edge) i j h 3 1 = true) :
    ¬ InRationalSpan edge (tag edge i) (tag edge j) (tag edge h) := by
  have he : edge ∈ allPartitions := enumRgs_exact.mpr ⟨l,canon⟩
  have hd : ¬ (h = i ∨ h = j) := fun e => e.elim hn₁ hn₂
  have hk : (edge,tag edge i,tag edge j,tag edge h) ∈ turnKeys31 edge := by
    unfold turnKeys31
    exact List.mem_flatMap.mpr ⟨i,hi,List.mem_flatMap.mpr ⟨j,hj,
      List.mem_filterMap.mpr ⟨h,hh,by simp [hd,ht]⟩⟩⟩
  have hm : (edge,tag edge i,tag edge j,tag edge h) ∈ candidateKeys31 :=
    List.mem_flatMap.mpr ⟨edge,List.mem_filter.mpr ⟨he,hb⟩,hk⟩
  rw [candidateKeys31_exact] at hm
  exact not_span_of_key_in_inspected hm

open Lean in
run_cmd do
  for n in [``allPartitions_nodup,``base_scan_exact,``base_scan_count,``candidateKeys31_exact,
            ``candidateKeys31_count,``candidateKeys31_nodup,``checker_cannot_span31] do
    let used ← Lean.collectAxioms n
    unless used.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"

end AK3.RestartSlots
