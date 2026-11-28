import AK3EAxisOrientation

namespace AK3.ESymbolic.Axis
open Verify.AtomicSemantics (Word Letter)
open AK3.Terminal.SPSM.E3Graph
open AK3.ESignedLoops
open AK3.ESymbolic.Theta (arm_levels opposite)

def edgeLeft (k : Nat) : Nat × Nat := (k,0)
def edgeRight (k : Nat) : Nat × Nat := (0,k)

inductive WedgeStep (G H : Graph Nat) : (Nat×Nat) → Letter → (Nat×Nat) → Prop
  | left {u a v} : G.edge u a=some v → WedgeStep G H (edgeLeft u) a (edgeLeft v)
  | right {u a v} : H.edge u a=some v → WedgeStep G H (edgeRight u) a (edgeRight v)

def Separate (G H : Graph Nat) : Prop :=
  ∀ a u v, G.edge 0 a=some u → H.edge 0 a=some v → False

theorem wedge_functional {G H : Graph Nat} (sep : Separate G H) {u a v t}
    (S : WedgeStep G H u a v) (T : WedgeStep G H u a t) : v=t := by
  have f {i j} (E : edgeLeft i=edgeLeft j) : i=j := congrArg Prod.fst E
  have g {i j} (E : edgeRight i=edgeRight j) : i=j := congrArg Prod.snd E
  have cross {i j} (E : edgeLeft i=edgeRight j) : i=0 ∧ j=0 :=
    ⟨congrArg Prod.fst E,(congrArg Prod.snd E).symm⟩
  have S' := show ∃ u', u'=u ∧ WedgeStep G H u' a v from ⟨u,rfl,S⟩
  have T' := show ∃ u', u'=u ∧ WedgeStep G H u' a t from ⟨u,rfl,T⟩
  clear S T
  obtain ⟨su,es,S⟩ := S'
  obtain ⟨tu,et,T⟩ := T'
  cases S with
  | @left l _ m A =>
    cases T with
    | @left j _ k B =>
      have E := f (es.trans et.symm)
      subst j
      exact congrArg edgeLeft (Option.some.inj (A.symm.trans B))
    | @right j _ k B =>
      obtain ⟨El,Ej⟩ := cross (es.trans et.symm)
      exact False.elim (sep a m k (El ▸ A) (Ej ▸ B))
  | @right l _ m A =>
    cases T with
    | @left j _ k B =>
      obtain ⟨Ej,El⟩ := cross (et.trans es.symm)
      exact False.elim (sep a k m (Ej ▸ B) (El ▸ A))
    | @right j _ k B =>
      have E := g (es.trans et.symm)
      subst j
      exact congrArg edgeRight (Option.some.inj (A.symm.trans B))

open Classical in
noncomputable def wedgeEdge (G H : Graph Nat) (u : Nat×Nat) (a : Letter) : Option (Nat×Nat) :=
  if h : ∃ v, WedgeStep G H u a v then some (Classical.choose h) else none

theorem wedgeEdge_eq {G H : Graph Nat} (sep : Separate G H) {u a v} :
    wedgeEdge G H u a=some v ↔ WedgeStep G H u a v := by
  classical
  unfold wedgeEdge
  split
  · rename_i h
    constructor
    · intro e; cases e; exact Classical.choose_spec h
    · intro e; exact congrArg some (wedge_functional sep (Classical.choose_spec h) e)
  · rename_i h
    simp only [reduceCtorEq,false_iff]
    exact fun e=>h ⟨v,e⟩

noncomputable def wedge {G H : Graph Nat} (sep : Separate G H) : Graph (Nat×Nat) where
  edge := wedgeEdge G H
  back e := by
    apply (wedgeEdge_eq sep).mpr
    cases (wedgeEdge_eq sep).mp e with
    | left h => exact .left (G.back h)
    | right h => exact .right (H.back h)

theorem wedge_left {G H : Graph Nat} (S : Separate G H) : Hom G (wedge S) edgeLeft :=
  fun e=>(wedgeEdge_eq S).mpr (.left e)
theorem wedge_right {G H : Graph Nat} (S : Separate G H) : Hom H (wedge S) edgeRight :=
  fun e=>(wedgeEdge_eq S).mpr (.right e)

def Increases (G : Graph Nat) (σ : Fin 2→Bool) (K : Nat→Int) : Prop :=
  ∀ {a u v}, G.edge u a=some v → a.2=σ a.1 → K u<K v

theorem cycle_levels {w : Word} (R : FreeGroup.IsCyclicallyReduced w) (U : ∀ σ, ¬Signed σ w)
    (σ : Fin 2→Bool) : ∃ K : Nat→Int, K 0=0 ∧ Increases (graph R) σ K := by
  obtain ⟨K,zero,tail,strict⟩ := arm_levels σ w 0
    (fun up => False.elim (U σ up)) (fun dn => False.elim (U (opposite σ) dn))
  have eq (i : Nat) : K (position w i)=K i := by
    by_cases j : i=w.length
    · simp [position,j,zero,tail]
    · simp [position,j]
  refine ⟨K,zero,?_⟩
  intro a u v e s
  rcases step_cases ((picked_iff R).mp e) with ⟨i,hi,rfl,rfl,rfl⟩ | ⟨i,hi,rfl,rfl,rfl⟩ <;>
    rw [eq,eq]
  · exact (strict i hi).1 s
  · apply (strict i hi).2
    intro h
    change (!w[i].2)=σ w[i].1 at s
    rw [←h] at s
    have no : ∀ b : Bool, (!b)≠b := by decide +kernel
    exact no _ s

theorem wedge_rank {G H : Graph Nat} (S : Separate G H)
    (A : ∀ σ, ∃ K : Nat→Int, K 0=0 ∧ Increases G σ K)
    (B : ∀ σ, ∃ K : Nat→Int, K 0=0 ∧ Increases H σ K) :
    NoSignedLoops (wedge S) := by
  intro σ u r nr sr e
  obtain ⟨L,lz,LH⟩ := A σ
  obtain ⟨R,rz,RH⟩ := B σ
  let rank (p : Nat×Nat) := L p.1+R p.2
  have step {a u v} (e : (wedge S).edge u a=some v) (s : a.2=σ a.1) : rank u<rank v := by
    cases (wedgeEdge_eq S).mp e with
    | left h => simpa [rank, edgeLeft,rz] using LH h s
    | right h => simpa [rank,edgeRight,lz] using RH h s
  have high {u v : Nat×Nat} {a : Word} (T : (wedge S).walk u a=some v) (Q : Signed σ a) :
      rank u+(a.length:Int)≤rank v := by
    induction a generalizing u with
    | nil =>
      have e : u=v := Option.some.inj T
      subst v
      simp
    | cons a w ih =>
      obtain ⟨t,e,h⟩ := walk_split (wedge S) (show (wedge S).walk u ([a]++w)=some v from T)
      have e' : (wedge S).edge u a=some t := by simpa [Graph.walk] using e
      have x := step e' (Q a List.mem_cons_self)
      have y := ih h (fun b bmem=>Q b (.tail _ bmem))
      simp only [List.length_cons,Nat.cast_add]
      omega
  have q := high e sr
  have hn := List.length_pos_iff.mpr nr
  omega

theorem wedge_pair {Z : Type} {G : Graph Z} (H : NoSignedLoops G)
    (U V : CyclicRead G) (P : ∀ a, Germ U.word a → Germ V.word a → False) :
    AcceptedPair U.value V.value := by
  have sep : Separate (graph U.reduced) (graph V.reduced) :=
    fun a _ _ e f => P a (cycle_germ U.reduced e) (cycle_germ V.reduced f)
  have NU : ∀ σ, ¬Signed σ U.word := fun σ h=>H σ U.vertex U.word U.nonempty h U.path
  have NV : ∀ σ, ¬Signed σ V.word := fun σ h=>H σ V.vertex V.word V.nonempty h V.path
  apply pair_of_loops (wedge_rank sep (cycle_levels U.reduced NU) (cycle_levels V.reduced NV))
    (raw_loop _ (walk_hom (wedge_left sep) (head_read U.reduced)))
  exact raw_loop _ (walk_hom (wedge_right sep) (head_read V.reduced))

open Lean in
run_cmd do
  for d in [``wedge_functional,``wedge_rank,``cycle_levels,``wedge_pair] do
    unless (← Lean.collectAxioms d).all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {d}"
end AK3.ESymbolic.Axis
