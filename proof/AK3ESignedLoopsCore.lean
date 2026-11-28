import AK3EUniqueBridgeCore
import AK3TerminalSPSME3FreeCyclic

namespace AK3.ESignedLoops
open Verify.AtomicSemantics (Letter Word)
open AK3.Terminal.SPSM.E3Graph
open FreeGroup

def Signed (σ : Fin 2 → Bool) (w : Word) : Prop :=
  ∀ a ∈ w, a.2=σ a.1

def NoSignedLoops {V : Type} (G : Graph V) : Prop :=
  ∀ (σ : Fin 2 → Bool) (v : V) (w : Word),
    w≠[] → Signed σ w → G.walk v w ≠ some v

def Increasing {V : Type} (G : Graph V) (σ : Fin 2 → Bool) (level : V→ℕ) : Prop :=
  ∀ (u v : V) (a : Letter), a.2=σ a.1 → G.edge u a=some v → level u<level v

theorem signed_walk_rank {V : Type} (G : Graph V) {σ : Fin 2 → Bool} {level : V→ℕ}
    (inc : Increasing G σ level) {u v : V} {w : Word}
    (hs : Signed σ w) (h : G.walk u w=some v) : level u+w.length≤level v := by
  induction w generalizing u with
  | nil =>
    have e : u=v := Option.some.inj h
    subst v
    simp
  | cons a w ih =>
    obtain ⟨t,ht,hw⟩ := walk_split G (show G.walk u ([a]++w)=some v from h)
    have e : G.edge u a=some t := by simpa [Graph.walk] using ht
    have he := inc u t a (hs a (List.mem_cons_self)) e
    have b := ih (fun a ha => hs a (List.mem_cons_of_mem _ ha)) hw
    simp only [List.length_cons]
    omega

theorem noSigned_of_ranks {V : Type} (G : Graph V)
    (h : ∀ σ, ∃ level, Increasing G σ level) : NoSignedLoops G := by
  intro σ v w hn hs hloop
  obtain ⟨level,inc⟩ := h σ
  have b := signed_walk_rank G inc hs hloop
  have p := List.length_pos_iff.mpr hn
  omega

theorem noSigned_of_hom {V W : Type} {G : Graph V} {T : Graph W} {f : V→W}
    (h : Hom G T f) (ht : NoSignedLoops T) : NoSignedLoops G := by
  intro σ v w hn hs hw
  exact ht σ (f v) w hn hs (walk_hom h hw)

theorem signed_reduced {σ : Fin 2 → Bool} {w : Word} (h : Signed σ w) :
    IsReduced w := by
  induction w with
  | nil => exact IsReduced.nil
  | cons a l ih =>
    cases l with
    | nil => exact IsReduced.singleton
    | cons b l =>
      refine isReduced_cons_cons.mpr ⟨?_,ih (fun z hz=>h z (List.mem_cons_of_mem _ hz))⟩
      intro e
      rw [h a (List.mem_cons_self),h b (List.mem_cons_of_mem _ List.mem_cons_self),e]

theorem signed_cyclic {σ : Fin 2 → Bool} {w : Word} (h : Signed σ w) :
    IsCyclicallyReduced w := by
  refine ⟨signed_reduced h,?_⟩
  intro a ha b hb eq
  rw [h a (List.mem_of_mem_getLast? ha),h b (List.mem_of_mem_head? hb),eq]

theorem signed_cyclic_conjugate_forbidden {V : Type} (G : Graph V)
    (H : NoSignedLoops G) {v : V} {u c : Verify.F} {σ : Fin 2 → Bool} {w : Word}
    (hu : u∈loops G v) (hn : w≠[]) (hs : Signed σ w) :
    (mk w : Verify.F) ≠ c*u*c⁻¹ := by
  intro e
  let a := reduceCyclically u.toWord
  let b : Verify.F := mk (reduceCyclically.conjugator u.toWord)
  have ueq : u=b*mk a*b⁻¹ := by
    dsimp only [b,a]
    rw [inv_mk,mul_mk,mul_mk,reduceCyclically.conj_conjugator_reduceCyclically,mk_toWord]
  let g := c*b
  have gEq : (mk w : Verify.F) = g*mk a*g⁻¹ := by
    rw [e,ueq]
    dsimp only [g]
    group
  have rot := conj_spelling_rotated g.toWord a w isReduced_toWord
    (reduceCyclically.isCyclicallyReduced isReduced_toWord)
    (signed_cyclic hs) (by simpa only [mk_toWord] using gEq)
  obtain ⟨p,q,ha,hw⟩ := rotation_split rot
  obtain ⟨s,lp⟩ := loop_cyclic_core G hu
  have an : a≠[] := by
    intro hz
    have z := List.append_eq_nil_iff.mp (ha.symm.trans hz)
    exact hn (by simp [hw,z.1,z.2])
  have sa : Signed σ a := by
    intro l hl
    apply hs l
    rw [ha,List.mem_append] at hl
    rw [hw,List.mem_append]
    exact hl.symm
  exact H σ s a an sa lp

open Lean in
run_cmd do
  for d in [``signed_walk_rank,``noSigned_of_ranks,``noSigned_of_hom,``signed_cyclic,``signed_cyclic_conjugate_forbidden] do
    unless (← Lean.collectAxioms d).all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {d}"
end AK3.ESignedLoops
