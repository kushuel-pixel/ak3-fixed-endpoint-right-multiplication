import CapSeal

namespace AK3.SSeven.FreeCap.Scaffold

inductive Kind where
  | stem (cell : Nat)
  | face (cell : Nat)
  | exceptional
  deriving DecidableEq

inductive Node where
  | root
  | atEdge (kind : Kind) (slot : Nat)
  deriving DecidableEq

abbrev EdgeKey := Kind × Nat

structure Dart where
  key : EdgeKey
  source : Node
  target : Node
  letter : Letter
  deriving DecidableEq

def Dart.flip (d : Dart) : Dart :=
  ⟨d.key,d.target,d.source,(d.letter.1,!d.letter.2)⟩

theorem Dart.flip_flip (d : Dart) : d.flip.flip = d := by
  rcases d with ⟨k,a,b,g,s⟩
  cases s <;> rfl

def back (ds : List Dart) : List Dart := ds.reverse.map Dart.flip

def letters (ds : List Dart) : Word := ds.map Dart.letter

theorem letters_back (ds : List Dart) : letters (back ds) = FreeGroup.invRev (letters ds) := by
  simp [letters,back,FreeGroup.invRev,List.map_reverse,List.map_map,Function.comp_def,Dart.flip]

inductive Walk : Node → List Dart → Node → Prop
  | nil (a) : Walk a [] a
  | cons (d) {ds b} : Walk d.target ds b → Walk d.source (d::ds) b

theorem Walk.join {a b c : Node} {ds es : List Dart}
    (h : Walk a ds b) (j : Walk b es c) : Walk a (ds++es) c := by
  induction h with
  | nil => exact j
  | cons d q ih => exact .cons _ (ih j)

theorem Walk.back {a b : Node} {ds : List Dart} (h : Walk a ds b) :
    Walk b (Scaffold.back ds) a := by
  induction h with
  | nil => exact .nil _
  | cons d q ih =>
    simp only [Scaffold.back,List.reverse_cons,List.map_append,List.map_cons,List.map_nil]
    exact ih.join (.cons d.flip (.nil _))

/-- Each side has a stable key, and positions on the original boundary
are preserved even when legs have the same underlying free letter. -/
def chain (k : Kind) (j : Nat) (v : Nat → Node) : Word → List Dart
  | [] => []
  | l::ls => ⟨(k,j),v j,v (j+1),l⟩ :: chain k (j+1) v ls

theorem chain_letters (k : Kind) (j : Nat) (v : Nat → Node) (w : Word) :
    letters (chain k j v w) = w := by
  induction w generalizing j with
  | nil => rfl
  | cons a w ih => exact congrArg (List.cons a) (ih (j+1))

theorem chain_walk (k : Kind) (j : Nat) (v : Nat → Node) (w : Word) :
    Walk (v j) (chain k j v w) (v (j+w.length)) := by
  induction w generalizing j with
  | nil => exact .nil _
  | cons a w ih =>
    have e : j+(a::w).length=j+1+w.length := by simp; omega
    rw [e]
    exact .cons ⟨(k,j),v j,v (j+1),a⟩ (ih (j+1))

theorem chain_key (k : Kind) (j : Nat) (v : Nat → Node) (w : Word) :
    (chain k j v w).map Dart.key = (List.range' j w.length).map (Prod.mk k) := by
  induction w generalizing j with
  | nil => rfl
  | cons a w ih =>
    simp only [chain,List.map_cons,List.length_cons,List.range'_succ]
    rw [ih]

#print axioms Walk.back
#print axioms chain_walk
#print axioms chain_key
end AK3.SSeven.FreeCap.Scaffold
