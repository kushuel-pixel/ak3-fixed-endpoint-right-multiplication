import ExactPartners

namespace AK3.SSeven.FreeCap.ScaffoldBands
open Equiv CapSchedule Scaffold BandOverlay BandDeletion

theorem core_present (i : Nat) (ds : List Cell) {d : Dart} (h : d ∈ core i ds) :
    d ∈ allDarts i ds :=
  (allDarts_perm i ds).mem_iff.mpr (List.mem_append_left _ h)

def inScaffold (i : Nat) (ds : List Cell) (d : {x // x ∈ core i ds}) :
    Occurrence i ds := ⟨d.val,core_present i ds d.property⟩

def scaffoldPairs (i : Nat) (ds : List Cell) : List (Occurrence i ds × Occurrence i ds) :=
  (core i ds).attach.map fun p =>
    (inScaffold i ds p,scaffoldOpposite i ds (inScaffold i ds p))

theorem scaffold_pair_rule (i : Nat) (ds : List Cell)
    (e : Occurrence i ds × Occurrence i ds) (h : e∈scaffoldPairs i ds) :
    scaffoldOpposite i ds e.1 = e.2 ∧ scaffoldOpposite i ds e.2 = e.1 := by
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
  exact ⟨rfl,(scaffoldOpposite i ds).left_inv _⟩

theorem scaffold_used (i : Nat) (ds : List Cell) :
    (used (scaffoldPairs i ds)).map Subtype.val =
      (core i ds).flatMap (fun d => [d,d.flip]) := by
  change ((scaffoldPairs i ds).flatMap _).map _ = _
  simp only [scaffoldPairs,List.map_flatMap,List.flatMap_map]
  have h : ((core i ds).attach.flatMap
        (fun p => [p.val,p.val.flip])) = (core i ds).flatMap (fun d => [d,d.flip]) := by
    rw [← List.flatMap_map Subtype.val (fun d : Dart => [d,d.flip]), List.attach_map_subtype_val]
  exact h

theorem flatten_flip_perm (l : List Dart) :
    (l.flatMap (fun d => [d,d.flip])).Perm (l++l.map Dart.flip) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (a::a.flip::l.flatMap (fun d => [d,d.flip])).Perm
      (a::(l++a.flip::l.map Dart.flip))
    exact ((ih.cons _).trans List.perm_middle.symm).cons _

theorem scaffold_ports (i : Nat) (ds : List Cell) :
    ((used (scaffoldPairs i ds)).map Subtype.val).Perm (allDarts i ds) := by
  rw [scaffold_used]
  exact (flatten_flip_perm _).trans (allDarts_perm i ds).symm

theorem scaffold_ports_distinct (i : Nat) (ds : List Cell) :
    (used (scaffoldPairs i ds)).Nodup := by
  have h := (scaffold_ports i ds).nodup_iff.mpr (dart_nodup i ds)
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map] at h
  exact List.nodup_iff_pairwise_ne.mpr (h.imp (fun ne eq => ne (congrArg Subtype.val eq)))

theorem scaffold_ports_all (i : Nat) (ds : List Cell) (x : Occurrence i ds) :
    x ∈ used (scaffoldPairs i ds) := by
  have h := (scaffold_ports i ds).mem_iff.mpr x.property
  obtain ⟨y,m,e⟩ := List.mem_map.mp h
  have eq : y=x := Subtype.ext e
  exact eq ▸ m

#print axioms scaffold_pair_rule
#print axioms scaffold_ports
#print axioms scaffold_ports_distinct
end AK3.SSeven.FreeCap.ScaffoldBands
