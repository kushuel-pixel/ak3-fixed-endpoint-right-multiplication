import FiberMate

namespace AK3.SSeven.FreeCap.ComponentCensus
open Equiv SewnCount ScaffoldBands BandDeletion Switch CapSchedule Surgery

theorem collapse_each_euler (h : yQ=1) :
    ∃ (ds : List Cell) (tr : List (Boundary ds×Boundary ds)),
      let p := actualRotation ds
      let bands := actualBands ds tr
      (used bands).Nodup ∧
        ∀ k : Components p bands,
          Nat.card (Orbits (localV p bands k)) + Nat.card (Orbits (localF p bands k)) =
            (localPairs p bands k).length + 2 := by
  obtain ⟨ds,tr,nd,gap0⟩ := collapse_components_ready h
  refine ⟨ds,tr,nd,?_⟩
  intro k
  have z := all_pieces_zero (actualRotation ds) (actualBands ds tr) nd gap0 k
  dsimp only [pieceGap] at z
  rw [local_v_count,local_f_count,local_e_count]
  change Nat.card (Fiber (vTag (actualRotation ds) (actualBands ds tr)) k) +
    Nat.card (Fiber (fTag (actualRotation ds) (actualBands ds tr)) k) =
    Nat.card (Fiber (eTag (actualRotation ds) (actualBands ds tr)) k) + 2
  omega

#print axioms collapse_each_euler
end AK3.SSeven.FreeCap.ComponentCensus
