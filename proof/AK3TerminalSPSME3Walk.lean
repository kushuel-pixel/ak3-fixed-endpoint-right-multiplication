import AK3TerminalSPSMChecks
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

namespace AK3.Terminal.SPSM.E3Graph
open Verify.AtomicSemantics (Letter Word)
open FreeGroup

def flip (a : Letter) : Letter := (a.1, !a.2)
@[simp] theorem flip_flip (a : Letter) : flip (flip a)=a := by cases a; simp [flip]
@[simp] theorem inv_single (a : Letter) : invRev [a]=[flip a] := rfl

/-- A partial deterministic inverse-labelled graph, not necessarily a core. -/
structure Graph (V : Type) where
  edge : V → Letter → Option V
  back : ∀ {u v : V} {a : Letter}, edge u a=some v → edge v (flip a)=some u

def Graph.walk {V : Type} (G : Graph V) (s : V) : Word → Option V
  | [] => some s
  | a::w => (G.edge s a).bind (fun t=>G.walk t w)

theorem walk_append {V : Type} (G : Graph V) (u : V) (a b : Word) :
    G.walk u (a++b)=(G.walk u a).bind (fun v=>G.walk v b) := by
  induction a generalizing u with
  | nil => rfl
  | cons x a ih =>
    cases e : G.edge u x <;> simp [Graph.walk,e,ih]

theorem walk_split {V : Type} (G : Graph V) {u v : V} {a b : Word}
    (h : G.walk u (a++b)=some v) : ∃ t, G.walk u a=some t ∧ G.walk t b=some v := by
  rw [walk_append] at h
  cases e : G.walk u a with
  | none => simp [e] at h
  | some t =>
    rw [e] at h
    exact ⟨t,rfl,h⟩

theorem walk_join {V : Type} (G : Graph V) {u v t : V} {a b : Word}
    (aP : G.walk u a=some t) (bP : G.walk t b=some v) :
    G.walk u (a++b)=some v := by rw [walk_append,aP]; exact bP

theorem walk_inv {V : Type} (G : Graph V) {u v : V} {a : Word}
    (h : G.walk u a=some v) : G.walk v (invRev a)=some u := by
  induction a generalizing u v with
  | nil =>
    have e : u=v := Option.some.inj h
    subst v
    rfl
  | cons x a ih =>
    have ⟨t,b,c⟩ := walk_split G (show G.walk u ([x]++a)=some v from h)
    have e : G.edge u x=some t := by simpa [Graph.walk] using b
    rw [invRev_cons,inv_single]
    exact walk_join G (ih c) (by simpa [Graph.walk] using G.back e)

theorem walk_step {V : Type} (G : Graph V) {u v : V} {a b : Word}
    (r : Red.Step a b) (h : G.walk u a=some v) : G.walk u b=some v := by
  cases r with
  | @not l q x s =>
    obtain ⟨t,L,h⟩ := walk_split G h
    have e : G.walk t ((x,s)::(x,!s)::q)=some v := h
    cases T : G.edge t (x,s) with
    | none => simp [Graph.walk,T] at e
    | some z =>
      have hz : G.edge z (x,!s)=some t := G.back T
      exact walk_join G L (by simpa [Graph.walk,T,hz] using e)

theorem walk_red {V : Type} (G : Graph V) {u v : V} {a b : Word}
    (r : Red a b) (h : G.walk u a=some v) : G.walk u b=some v := by
  induction r with
  | refl => exact h
  | tail _ t ih => exact walk_step G t ih

theorem walk_reduce {V : Type} (G : Graph V) {u v : V} {a : Word}
    (h : G.walk u a=some v) : G.walk u (reduce a)=some v :=
  walk_red G reduce.red h

def loops {V : Type} (G : Graph V) (u : V) : Subgroup Verify.F where
  carrier := {z | G.walk u z.toWord=some u}
  one_mem' := by change G.walk u (1 : Verify.F).toWord=some u; rw [toWord_one]; rfl
  mul_mem' {x y} hx hy := by
    change G.walk u (x*y).toWord=some u
    rw [toWord_mul]
    exact walk_reduce G (walk_join G hx hy)
  inv_mem' {x} hx := by
    change G.walk u x⁻¹.toWord=some u
    rw [toWord_inv]
    exact walk_inv G hx

theorem raw_loop {V : Type} (G : Graph V) {u : V} {w : Word}
    (h : G.walk u w=some u) : mk w∈loops G u := by
  change G.walk u (mk w).toWord=some u
  rw [toWord_mk]
  exact walk_reduce G h

theorem loops_rebase {V : Type} (G : Graph V) {u v : V} {w : Word}
    (h : G.walk u w=some v) {z : Verify.F} (hz : z∈loops G u) :
    (mk w)⁻¹*z*mk w∈loops G v := by
  have hw := walk_join G (walk_join G (walk_inv G h) hz) h
  have hh := raw_loop G hw
  rwa [←mul_mk,←mul_mk,←inv_mk,mk_toWord] at hh

def Hom {V W : Type} (G : Graph V) (H : Graph W) (f : V→W) : Prop :=
  ∀ {u v : V} {a : Letter}, G.edge u a=some v → H.edge (f u) a=some (f v)

theorem walk_hom {V W : Type} {G : Graph V} {H : Graph W} {f : V→W}
    (m : Hom G H f) {u v : V} {w : Word} (h : G.walk u w=some v) :
    H.walk (f u) w=some (f v) := by
  induction w generalizing u with
  | nil =>
    have e : u=v := Option.some.inj h
    subst v
    rfl
  | cons a w ih =>
    cases e : G.edge u a with
    | none => simp [Graph.walk,e] at h
    | some t =>
      have ht : G.walk t w=some v := by simpa [Graph.walk,e] using h
      simpa [Graph.walk,m e] using ih ht

theorem loops_hom {V W : Type} {G : Graph V} {H : Graph W} {f : V→W}
    (m : Hom G H f) (u : V) : loops G u ≤ loops H (f u) := fun _ hz => walk_hom m hz

open Lean in
run_cmd do
  for d in [``walk_red,``walk_inv,``loops,``raw_loop,``loops_rebase,``loops_hom] do
    let qs ← Lean.collectAxioms d
    unless qs.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {qs}"

end AK3.Terminal.SPSM.E3Graph
