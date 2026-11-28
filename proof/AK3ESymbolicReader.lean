import AK3EUniqueBridgeCore

namespace AK3.ESymbolic
open Verify.AtomicSemantics (Letter Word)
open AK3.Terminal.SPSM.E3Graph

abbrev Demand := ℕ × Letter
abbrev Memory := List Demand
abbrev Symbolic (V : Type) := V → Letter → Option (V × Option Demand)

def register (S : Memory) : Option Demand → Option Memory
  | none => some S
  | some (i,a) =>
    if S.all (fun q => decide (q.1≠i ∨ q.2=a)) then some ((i,a)::S) else none

def Consistent (L : ℕ→Letter) (S : Memory) : Prop :=
  ∀ q∈S, L q.1=q.2

def Compatible (L : ℕ→Letter) : Option Demand → Prop
  | none => True
  | some (i,a) => L i=a

theorem register_consistent (L : ℕ→Letter) (S : Memory) (d : Option Demand)
    (hS : Consistent L S) (hd : Compatible L d) :
    ∃ T, register S d=some T ∧ Consistent L T := by
  cases d with
  | none => exact ⟨S,rfl,hS⟩
  | some d =>
    rcases d with ⟨k,a⟩
    have gate : (S.all (fun q => decide (q.1≠k ∨ q.2=a)))=true := by
      apply List.all_eq_true.mpr
      intro q hq
      apply decide_eq_true
      by_cases e : q.1=k
      · exact Or.inr ((hS q hq).symm.trans (e ▸ hd))
      · exact Or.inl e
    refine ⟨(k,a)::S,by rw [register,ite_eq_left gate],?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl|hq
    · exact hd
    · exact hS q hq

def run {V : Type} (T : Symbolic V) (s : V) (S : Memory) : Word → Option (V × Memory)
  | [] => some (s,S)
  | a::w => (T s a).bind (fun (t,d) => (register S d).bind (fun D => run T t D w))

def Refines {V : Type} (G : Graph V) (T : Symbolic V) (L : ℕ→Letter) : Prop :=
  ∀ {s t : V} {a : Letter}, G.edge s a=some t →
    ∃ d, T s a=some (t,d) ∧ Compatible L d

theorem concrete_walk_refines {V : Type} {G : Graph V} {T : Symbolic V} {L : ℕ→Letter}
    (h : Refines G T L) {w : Word} {s t : V} (hw : G.walk s w=some t)
    (S : Memory) (hS : Consistent L S) :
    ∃ D, run T s S w=some (t,D) ∧ Consistent L D := by
  induction w generalizing s S with
  | nil =>
    have e : s=t := Option.some.inj hw
    subst t
    exact ⟨S,rfl,hS⟩
  | cons a w ih =>
    cases ed : G.edge s a with
    | none => simp [Graph.walk,ed] at hw
    | some u =>
      have rest : G.walk u w=some t := by simpa [Graph.walk,ed] using hw
      obtain ⟨d,e,ok⟩ := h ed
      obtain ⟨S',s',c'⟩ := register_consistent L S d hS ok
      obtain ⟨D,hd,hD⟩ := ih rest S' c'
      exact ⟨D,by simp [run,e,s',hd],hD⟩

theorem concrete_cannot_read_when_rejected {V : Type} {G : Graph V} {T : Symbolic V}
    {L : ℕ→Letter} (h : Refines G T L) {s t : V} {w : Word}
    (r : run T s [] w=none) : G.walk s w≠some t := by
  intro hw
  obtain ⟨D,x,_⟩ := concrete_walk_refines h hw [] (by simp [Consistent])
  rw [r] at x
  cases x

open Lean in
run_cmd do
  for d in [``register_consistent,``concrete_walk_refines,``concrete_cannot_read_when_rejected] do
    unless (← Lean.collectAxioms d).all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {d}"
end AK3.ESymbolic
