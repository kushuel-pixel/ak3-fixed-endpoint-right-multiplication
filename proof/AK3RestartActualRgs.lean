import AK3RestartActualPortsBands
import AK3RestartRgsEncode

namespace AK3.RestartPorts
open AK3.Class31Orbit (fQuot)
open AK3.RestartCoset
open AK3.RestartEncode AK3.RestartSlots
noncomputable section

local instance edgeDecEq (J : Subgroup fQuot) : DecidableEq (Edges J) := Classical.decEq _
local instance lineDecEq (J : Subgroup fQuot) : DecidableEq (Lines J) := Classical.decEq _

variable (J : Subgroup fQuot)

def edgeList : List (Edges J) := List.ofFn (bandEdge J)
def actualRgs : List ℕ := labels [] (edgeList J)

theorem actualRgs_length : (actualRgs J).length = 8 := by
  simp [actualRgs,labels_length,edgeList]

theorem actualRgs_valid : Rgs 0 (actualRgs J) := labels_rgs [] _

theorem actualRgs_catalogue : actualRgs J ∈ allPartitions :=
  enumRgs_exact.mpr ⟨actualRgs_length J,actualRgs_valid J⟩

def actualTag (i : Fin 8) : ℕ := (actualRgs J)[i.val]?.getD 0

theorem actualTag_index (i : Fin 8) :
    actualTag J i = (orderedSeen [] (edgeList J)).idxOf (bandEdge J i) := by
  have h : (edgeList J)[i.val]? = some (bandEdge J i) := by
    simp only [edgeList,List.getElem?_ofFn,dite_eq_left i.isLt]
  unfold actualTag actualRgs
  rw [labels_index,List.getElem?_map,h]
  rfl

theorem actualTag_iff (i j : Fin 8) :
    actualTag J i = actualTag J j ↔ bandEdge J i = bandEdge J j := by
  rw [actualTag_index,actualTag_index]
  apply List.idxOf_inj
  apply (orderedSeen_mem [] _ _).mpr
  exact Or.inr (List.mem_of_getElem? (by simp only [edgeList,List.getElem?_ofFn,dite_eq_left i.isLt] : (edgeList J)[i.val]? = some (bandEdge J i)))

def lineList : List (Lines J) := List.ofFn (vertexLine J)
def lineCode (i : Fin 6) : ℕ := (lineList J).idxOf (vertexLine J i)

theorem lineCode_iff (i j : Fin 6) :
    lineCode J i = lineCode J j ↔ vertexLine J i = vertexLine J j := by
  apply List.idxOf_inj
  exact List.mem_of_getElem? (by simp only [lineList,List.getElem?_ofFn,dite_eq_left i.isLt] : (lineList J)[i.val]? = some (vertexLine J i))

end
open Lean in
run_cmd do
  for n in [``actualRgs_catalogue,``actualTag_iff,``lineCode_iff] do
    let used ← Lean.collectAxioms n
    unless used.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartPorts
