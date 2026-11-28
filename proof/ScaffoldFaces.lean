import ScaffoldWalk

namespace AK3.SSeven.FreeCap.Scaffold
open FreeGroup

def armNode (i j : Nat) : Node :=
  if j=0 then .root else .atEdge (.stem i) j

def loopNode (i m l j : Nat) : Node :=
  if j=0 ∨ j=l then armNode i m else .atEdge (.face i) j

def signed (d : Cell) : Word :=
  if d.sign then face d.kind else invRev (face d.kind)

def arm (i : Nat) (d : Cell) : List Dart := chain (.stem i) 0 (armNode i) d.stem
def rim (i : Nat) (d : Cell) : List Dart :=
  chain (.face i) 0 (loopNode i d.stem.length (signed d).length) (signed d)

def block (i : Nat) (d : Cell) : List Dart := arm i d ++ rim i d ++ back (arm i d)

theorem arm_walk (i : Nat) (d : Cell) : Walk .root (arm i d) (armNode i d.stem.length) := by
  simpa [arm,armNode] using chain_walk (.stem i) 0 (armNode i) d.stem

theorem rim_walk (i : Nat) (d : Cell) : Walk (armNode i d.stem.length) (rim i d)
    (armNode i d.stem.length) := by
  simpa [rim,loopNode] using
    chain_walk (.face i) 0 (loopNode i d.stem.length (signed d).length) (signed d)

theorem block_walk (i : Nat) (d : Cell) : Walk .root (block i d) .root :=
  ((arm_walk i d).join (rim_walk i d)).join (arm_walk i d).back

theorem letters_append (a b : List Dart) : letters (a++b)=letters a++letters b := by
  simp [letters]

theorem block_letters (i : Nat) (d : Cell) : letters (block i d) = boundary d := by
  simp [block,letters_append,letters_back,arm,rim,chain_letters,boundary,signed]

def exc : Dart := ⟨(.exceptional,0),.root,.root,C⟩

def outer (i : Nat) : List Cell → List Dart
  | [] => [exc]
  | d::ds => block i d ++ outer (i+1) ds

def inner (i : Nat) : List Cell → List (List Dart)
  | [] => [[exc.flip]]
  | d::ds => back (rim i d) :: inner (i+1) ds

def core (i : Nat) : List Cell → List Dart
  | [] => [exc]
  | d::ds => arm i d ++ rim i d ++ core (i+1) ds

theorem outer_letters (i : Nat) (ds : List Cell) : letters (outer i ds) = tape ds ++ [C] := by
  induction ds generalizing i with
  | nil => rfl
  | cons d ds ih =>
    simp [outer,letters_append,block_letters,ih,tape,List.append_assoc]

theorem outer_walk (i : Nat) (ds : List Cell) : Walk .root (outer i ds) .root := by
  induction ds generalizing i with
  | nil => exact .cons exc (.nil _)
  | cons d ds ih => exact (block_walk i d).join (ih (i+1))

theorem inner_walk (i : Nat) (ds : List Cell) :
    ∀ w ∈ inner i ds, ∃ a, Walk a w a := by
  induction ds generalizing i with
  | nil =>
    intro w m
    rcases List.mem_singleton.mp m with rfl
    exact ⟨.root,.cons exc.flip (.nil _)⟩
  | cons d ds ih =>
    intro w m
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨_,(rim_walk i d).back⟩
    · exact ih _ _ m

theorem inner_letters (i : Nat) (ds : List Cell) :
    (inner i ds).map letters = ds.map (fun d => invRev (signed d)) ++ [[c]] := by
  induction ds generalizing i with
  | nil => rfl
  | cons d ds ih =>
    change letters (back (rim i d)) :: (inner (i+1) ds).map letters = _
    rw [letters_back,ih]
    simp only [rim,chain_letters,List.map_cons,List.cons_append]

theorem inner_count (i : Nat) (ds : List Cell) : (inner i ds).length=ds.length+1 := by
  induction ds generalizing i with
  | nil => rfl
  | cons d ds ih => simp [inner,ih]

#print axioms outer_letters
#print axioms outer_walk
#print axioms inner_letters
#print axioms inner_walk
end AK3.SSeven.FreeCap.Scaffold
