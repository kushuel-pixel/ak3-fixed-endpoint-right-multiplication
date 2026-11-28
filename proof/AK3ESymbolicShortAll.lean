import AK3ESymbolicTopology00
import AK3ESymbolicTopologyShard01
import AK3ESymbolicTopologyShard05
import AK3ESymbolicTopologyShard09
import AK3ESymbolicTopologyShard13
import AK3ESymbolicTopologyShard17
import AK3ESymbolicTopologyShard21

namespace AK3.ESymbolic.Short
open Verify.AtomicSemantics (Letter Word)
open AK3.Terminal.SPSM.E3Graph

theorem allChecks (f : Family) (m : LengthIndex) :
    ExactTopology f m ∧ InverseOK f m ∧ PeriodOK f m := by
  fin_cases f <;> fin_cases m
  · exact ⟨exact_0_0,inverse_0_0,period_0_0⟩
  · exact ⟨exact_0_1,inverse_0_1,period_0_1⟩
  · exact ⟨exact_0_2,inverse_0_2,period_0_2⟩
  · exact ⟨exact_0_3,inverse_0_3,period_0_3⟩
  · exact ⟨exact_0_4,inverse_0_4,period_0_4⟩
  · exact ⟨exact_0_5,inverse_0_5,period_0_5⟩
  · exact ⟨exact_0_6,inverse_0_6,period_0_6⟩
  · exact ⟨exact_0_7,inverse_0_7,period_0_7⟩
  · exact ⟨exact_1_0,inverse_1_0,period_1_0⟩
  · exact ⟨exact_1_1,inverse_1_1,period_1_1⟩
  · exact ⟨exact_1_2,inverse_1_2,period_1_2⟩
  · exact ⟨exact_1_3,inverse_1_3,period_1_3⟩
  · exact ⟨exact_1_4,inverse_1_4,period_1_4⟩
  · exact ⟨exact_1_5,inverse_1_5,period_1_5⟩
  · exact ⟨exact_1_6,inverse_1_6,period_1_6⟩
  · exact ⟨exact_1_7,inverse_1_7,period_1_7⟩
  · exact ⟨exact_2_0,inverse_2_0,period_2_0⟩
  · exact ⟨exact_2_1,inverse_2_1,period_2_1⟩
  · exact ⟨exact_2_2,inverse_2_2,period_2_2⟩
  · exact ⟨exact_2_3,inverse_2_3,period_2_3⟩
  · exact ⟨exact_2_4,inverse_2_4,period_2_4⟩
  · exact ⟨exact_2_5,inverse_2_5,period_2_5⟩
  · exact ⟨exact_2_6,inverse_2_6,period_2_6⟩
  · exact ⟨exact_2_7,inverse_2_7,period_2_7⟩

def shortGraph (f : Family) (m : LengthIndex) (L : ℕ→Letter) : Graph Vertex :=
  concrete f m (allChecks f m).2.1 L

theorem short_exact_edge (f : Family) (m : LengthIndex) (L : ℕ→Letter)
    (u v : Vertex) (a : Letter) :
    (shortGraph f m L).edge u a=some v ↔ ∃ d, (u,a,v,d)∈arcs f m ∧ Compatible L d :=
  exact_concrete_edge f m (allChecks f m).1 _ L u v a

theorem short_all_periods (f : Family) (m : LengthIndex) (L : ℕ→Letter)
    (i : PetalStart) (sg : Bool) :
    (shortGraph f m L).walk (cycleVertex i) (period i sg)=some (cycleVertex i) ∧
      AK3.EUniqueBridge.UniqueStart (shortGraph f m L) (period i sg) :=
  period_unique_of_ok f m _ (allChecks f m).2.2 L i sg

def LegalTape (f : Family) (m : LengthIndex) (L : ℕ→Letter) : Prop :=
  ∀ i<length m, L i∈allowed f m i

theorem short_actual_bridge_edge (f : Family) (m : LengthIndex) (L : ℕ→Letter)
    (h : LegalTape f m L) (i : ℕ) (hi : i<length m) :
    (shortGraph f m L).edge (pos m i) (L i)=some (pos m (i+1)) := by
  apply (short_exact_edge f m L _ _ _).mpr
  refine ⟨some (i,L i),?_,rfl⟩
  unfold arcs
  apply List.mem_append.mpr
  left
  unfold forwardArcs
  apply List.mem_append.mpr
  right
  apply List.mem_flatMap.mpr
  refine ⟨i,List.mem_range.mpr hi,?_⟩
  exact List.mem_map.mpr ⟨L i,h i hi,rfl⟩

open Lean in
run_cmd do
  for d in [``allChecks,``short_exact_edge,``short_all_periods,``short_actual_bridge_edge] do
    unless (← Lean.collectAxioms d).all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {d}"
end AK3.ESymbolic.Short
