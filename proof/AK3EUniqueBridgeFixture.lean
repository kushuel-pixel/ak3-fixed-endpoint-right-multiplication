import AK3EUniqueBridgeCore

namespace AK3.EUniqueBridge.Fixture
open Verify.AtomicSemantics (Letter Word)
open AK3.Terminal.SPSM.E3Graph
open FreeGroup

abbrev Vertex := Fin 30
def x : Letter := (0,true)
def X : Letter := (0,false)
def y : Letter := (1,true)
def Y : Letter := (1,false)

def leftWord : Word := [X,y,y,y,x,Y,Y,Y,Y]
def rightWord : Word := [x,x,Y,Y,Y,Y,Y,X,y,y,y,y,y]
def marker : Word := [y,x,y,x,y,x,y]
def bridge : Word := [x]++marker++[x]

def leftVertex (i : Fin 9) : Vertex := ⟨i.val,by omega⟩
def rightVertex (i : Fin 13) : Vertex := ⟨9+i.val,by omega⟩

def traceEdges : Word → List Vertex → List (Vertex × Letter × Vertex)
  | a::as, u::v::vs => (u,a,v)::traceEdges as (v::vs)
  | _,_ => []

/-- Exactly the two cycles and the bridge, followed by their inverse edges. -/
def listed : List (Vertex × Letter × Vertex) :=
  traceEdges leftWord [0,1,2,3,4,5,6,7,8,0] ++
  traceEdges rightWord [9,10,11,12,13,14,15,16,17,18,19,20,21,9] ++
  traceEdges bridge [0,22,23,24,25,26,27,28,29,9]

def expected (u : Vertex) (a : Letter) : Option Vertex :=
  (listed ++ listed.map (fun (q : Vertex × Letter × Vertex) => (q.2.2,flip q.2.1,q.1))).findSome?
     (fun (q : Vertex × Letter × Vertex) => if u=q.1 ∧ a=q.2.1 then some q.2.2 else none)

def table : Array (Array Nat) := #[
  #[22,1,8,30],
  #[0,30,2,30],
  #[30,30,3,1],
  #[30,30,4,2],
  #[5,30,30,3],
  #[30,4,30,6],
  #[30,30,5,7],
  #[30,30,6,8],
  #[30,30,7,0],
  #[10,29,30,21],
  #[11,9,30,30],
  #[30,10,30,12],
  #[30,30,11,13],
  #[30,30,12,14],
  #[30,30,13,15],
  #[30,30,14,16],
  #[30,17,15,30],
  #[16,30,18,30],
  #[30,30,19,17],
  #[30,30,20,18],
  #[30,30,21,19],
  #[30,30,9,20],
  #[30,0,23,30],
  #[24,30,30,22],
  #[30,23,25,30],
  #[26,30,30,24],
  #[30,25,27,30],
  #[28,30,30,26],
  #[30,27,29,30],
  #[9,30,30,28]]

def raw (u : Vertex) (a : Letter) : Option Vertex :=
  let n := ((table[u.val]?.getD #[])[2*a.1.val+(if a.2 then 0 else 1)]?).getD 30
  if h : n<30 then some ⟨n,h⟩ else none

theorem exact_slots : ∀ u a, raw u a=expected u a := by decide +kernel

theorem back_check : ∀ u a, ((raw u a).map (fun v => decide (raw v (flip a)=some u))).getD true=true := by decide +kernel

def G : Graph Vertex where
  edge := raw
  back {u v a} h := by
    have e := back_check u a
    rw [h] at e
    exact of_decide_eq_true e

theorem left_word_exact : (mk leftWord : Verify.F) = AK3.Class31Entry.f := by decide +kernel

theorem left_read : G.walk 0 leftWord=some 0 := by decide +kernel
theorem right_read : G.walk 9 rightWord=some 9 := by decide +kernel
theorem bridge_read : G.walk 0 bridge=some 9 := by decide +kernel
theorem marker_read : G.walk 22 marker=some 29 := by decide +kernel
theorem marker_only : ∀ u : Vertex, (G.walk u marker).isSome = decide (u=22) := by decide +kernel

theorem marker_unique : UniqueStart G marker := by
  refine ⟨22,⟨29,marker_read⟩,?_⟩
  rintro u ⟨v,e⟩
  have k := marker_only u
  rw [e] at k
  exact of_decide_eq_true k.symm

theorem exact_generators_read :
    AK3.Class31Entry.f ∈ loops G 0 ∧
    (mk bridge * mk rightWord * (mk bridge)⁻¹ : Verify.F) ∈ loops G 0 := by
  constructor
  · rw [←left_word_exact]
    exact raw_loop G left_read
  · rw [inv_mk,mul_mk,mul_mk]
    exact raw_loop G (walk_join G (walk_join G bridge_read right_read) (walk_inv G bridge_read))

theorem entire_bridge_unique_both_directions :
    UniqueStart G bridge ∧ UniqueStart G (invRev bridge) := by
  have h : UniqueStart G bridge :=
    unique_factor_extends G marker_unique ⟨0,9,bridge_read⟩
  exact ⟨h,unique_inv G h⟩

open Lean in
run_cmd do
  for d in [``exact_slots,``back_check,``left_word_exact,``marker_unique,
      ``exact_generators_read,``entire_bridge_unique_both_directions] do
    unless (← Lean.collectAxioms d).all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {d}"
end AK3.EUniqueBridge.Fixture
