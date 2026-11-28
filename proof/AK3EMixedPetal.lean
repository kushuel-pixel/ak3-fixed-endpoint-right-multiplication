import AK3ECollarPositiveAll

namespace AK3.ESymbolic.Mixed
open Verify.AtomicSemantics (Letter Word)
open AK3.Terminal.SPSM.E3Graph
open AK3.EUniqueBridge.Fixture (x X y Y)
open Long

abbrev Family := Fin 2
def family (f : Family) : Short.Family := ⟨f.val,by omega⟩
def main (f : Family) : Letter := if f=0 then x else Y
def other (f : Family) : Letter := if f=0 then y else X
def labels (f : Family) : List Letter := [main f,other f]
def Signed (f : Family) (w : Word) : Prop := ∀ a∈w, a∈labels f
def Pure (f : Family) (w : Word) : Prop := ∀ a∈w, a=main f

theorem same_alphabet : ∀ f (a : Letter), a∈labels f ↔ a∈Short.alphabet (family f) := by decide +kernel

theorem legal_of_tape {f n L} (h : ∀ i<n, L i∈labels f)
    (h0 : L 0=main f) (h1 : L (n-1)=main f) : Legal (family f) n L := by
  refine ⟨fun i hi => (same_alphabet f _).mp (h i hi),?_,?_⟩
  · intro ff
    have e : f=0 := Fin.ext (congrArg (fun a : Short.Family => a.val) ff)
    simp [e,main] at h0 h1
    exact ⟨h0,h1⟩
  · intro ff
    have e : f=1 := Fin.ext (congrArg (fun a : Short.Family => a.val) ff)
    simpa [e,main] using And.intro h0 h1

def rank (f : Family) (u : Fin 22) : Nat :=
  ((if f=0 then #[3,2,4,5,6,7,6,5,4,5,6,7,6,5,4,3,2,0,1,2,3,4]
    else #[6,7,6,5,4,2,3,4,5,2,1,0,2,3,4,5,6,7,6,5,4,3])[u.val]?).getD 0

theorem rank_bound : ∀ f u, rank f u≤7 := by decide +kernel
theorem rank_strict : ∀ f u a v, a∈labels f → petal u a=some v →
    rank f u < rank f v := by decide +kernel

theorem petal_read_bound {f u v w} (signed : Signed f w)
    (h : petalGraph.walk u w=some v) : rank f u + w.length≤rank f v := by
  induction w generalizing u with
  | nil => cases h; simp
  | cons a w ih =>
    change ((petal u a).bind (fun t => petalGraph.walk t w))=some v at h
    cases e : petal u a with
    | none => simp [e] at h
    | some t =>
      have ht : petalGraph.walk t w=some v := by simpa [e] using h
      have h' := ih (fun b hb => signed b (.tail _ hb)) ht
      have hh := rank_strict f u a t (signed _ (List.mem_cons_self)) e
      simp only [List.length_cons]
      omega

def petalWords (f : Family) : Nat → Fin 22 → List (Word × Fin 22)
  | 0,u => [([],u)]
  | n+1,u => ([],u)::(labels f).flatMap (fun a =>
      match petal u a with
      | none => []
      | some v => (petalWords f n v).map (fun (w,e) => (a::w,e)))

theorem signed_petal_enumerated {f w u v} (hs : Signed f w) (k : Nat)
    (hk : w.length≤k) (h : petalGraph.walk u w=some v) :
    (w,v)∈petalWords f k u := by
  induction k generalizing w u with
  | zero =>
    obtain rfl : w=[] := List.length_eq_zero_iff.mp (by omega)
    cases h
    simp [petalWords]
  | succ k ih =>
    cases w with
    | nil => cases h; exact List.mem_cons_self
    | cons a w =>
      change ((petal u a).bind (fun t => petalGraph.walk t w))=some v at h
      cases e : petal u a with
      | none => simp [e] at h
      | some t =>
        have ht : petalGraph.walk t w=some v := by simpa [e] using h
        have ht' := ih (fun b hb => hs b (.tail _ hb)) (by simp at hk; omega) ht
        apply List.mem_cons_of_mem
        apply List.mem_flatMap.mpr
        refine ⟨a,hs a List.mem_cons_self,?_⟩
        simp only [e]
        exact List.mem_map.mpr ⟨(w,v),ht',rfl⟩

theorem petalWords_check : ∀ f (u : Fin 22),
    ((petalWords f 7 u).all (fun (w,v) =>
      decide ((w.head? = some (main f) ∧ w.getLast? = some (main f) ∨
               v=0 ∨ u=9) → w.all (fun a => decide (a=main f))=true)))=true :=
  by decide +kernel

theorem petal_pure {f w u v} (hs : Signed f w) (h : petalGraph.walk u w=some v)
    (endpoint : w.head?=some (main f) ∧ w.getLast?=some (main f) ∨ v=0 ∨ u=9) :
    Pure f w := by
  have H := petal_read_bound hs h
  have K : w.length ≤ 7 := by have := rank_bound f v; omega
  have E := signed_petal_enumerated hs 7 K h
  have C := List.all_eq_true.mp (petalWords_check f u) _ E
  have ee := of_decide_eq_true C endpoint
  exact fun a ha => of_decide_eq_true (List.all_eq_true.mp ee a ha)

open Lean in
run_cmd do
  for d in [``rank_strict,``petal_read_bound,``signed_petal_enumerated,``petalWords_check,``petal_pure] do
    unless (← Lean.collectAxioms d).all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {d}"
end AK3.ESymbolic.Mixed
