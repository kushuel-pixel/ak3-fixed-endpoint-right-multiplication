import AK3EOverlapRigidity

namespace AK3.ESymbolic.Overlap
open Verify.AtomicSemantics (Letter Word)
open AK3.Terminal.SPSM.E3Graph
open AK3.EUniqueBridge
open Long
open FreeGroup (invRev)

def Opposed (w : Word) : Prop := ∃ a, a∈w ∧ flip a∈w

theorem factor_mono {a b : Word} (f : Factor a b) {l : Letter} (h : l∈a) : l∈b := by
  obtain ⟨p,q,rfl⟩ := f
  exact List.mem_append_left q (List.mem_append_right p h)

theorem factor_opposed {a b} (F : Factor a b) (H : Opposed a) : Opposed b := by
  obtain ⟨c,hc,hi⟩ := H
  exact ⟨c,factor_mono F hc,factor_mono F hi⟩

theorem petal_opposed : ∀ i sg, Opposed (Short.period i sg) := by
  intro i sg
  exact ⟨(0,true),Short.petal_period_all_letters i sg _,Short.petal_period_all_letters i sg _⟩

/-- A cut at the end of an overlap avoiding a unique marker cannot remove
any of an exhibited full petal after that marker. -/
theorem after_marker_in_residual {w tail p m pet q : Word}
    (E : w++tail=p++m++pet++q) (A : ¬ Factor m w) :
    Factor pet tail := by
  have E' : w++tail=(p++m)++(pet++q) := by simpa only [List.append_assoc] using E
  have H : w.length < (p++m).length := by
    by_contra h
    have cut := congrArg (List.take w.length) E'
    rw [List.take_left,List.take_append,List.take_of_length_le (by omega)] at cut
    exact A ⟨p,(pet++q).take (w.length-(p++m).length),
      by simpa only [List.append_assoc] using cut⟩
  have e := congrArg (List.drop w.length) E'
  rw [List.drop_left,List.drop_append_of_le_length (by omega)] at e
  exact ⟨(p++m).drop w.length,q,by simpa only [List.append_assoc] using e⟩

theorem overlap_shorter_for_exhibited_row {T : Type} {G : Graph T} {s t u v : T}
    {m w row : Word} (U : UniqueStart G m) (neq : s≠t)
    (h : G.walk s w=some u) (k : G.walk t w=some v)
    (contains : Factor m row) (compatible : w.take row.length=row.take w.length) :
    w.length < row.length := by
  obtain ⟨p,q,E⟩ := contains
  by_contra hLen
  have eq : w.take row.length=row := compatible.trans (List.take_of_length_le (by omega))
  have E' : w=(p++m++q)++w.drop row.length :=
    (List.take_append_drop row.length w).symm.trans (congrArg (fun l => l++w.drop row.length) (eq.trans E))
  exact no_unique_factor U neq h k ⟨p,q++w.drop row.length,by simpa only [List.append_assoc] using E'⟩

theorem exposed_petal_residual {T : Type} {G : Graph T} {s t u v : T}
    {m w tail p q : Word} (U : UniqueStart G m) (neq : s≠t)
    (h : G.walk s w=some u) (k : G.walk t w=some v)
    (i : Short.PetalStart) (sg : Bool)
    (E : w++tail=p++m++Short.period i sg++q) :
    0 < tail.length ∧ Factor (Short.period i sg) tail ∧ Opposed tail := by
  have f := after_marker_in_residual E (no_unique_factor U neq h k)
  have o := factor_opposed f (petal_opposed i sg)
  have lt : 0 < tail.length := by
    obtain ⟨c,hc,_⟩ := o
    exact List.length_pos_of_mem hc
  exact ⟨lt,f,o⟩

theorem mixed_overlap_barrier {f z p a q s t u v r r'}
    (hs : Mixed.Signed f z) (hm : Mixed.other f∈z)
    (hl : z.head?=some (Mixed.main f)) (hr : z.getLast?=some (Mixed.main f))
    (neq : s≠t)
    (S : (graph (Mixed.tape_legal hs hl hr)).walk s (p++a++q)=some u)
    (T : (graph (Mixed.tape_legal hs hl hr)).walk t (p++a++q)=some v)
    (A : (graph (Mixed.tape_legal hs hl hr)).walk (.inl r) a=some (.inl r'))
    (red : NoBack a) : pside r=pside r' :=
  no_cross_subread _ (List.length_pos_of_mem hm) (mixed_marker f z)
    (Mixed.mixed_bridge_unique hs hm hl hr).1 neq S T A red

open Lean in
run_cmd do
  for d in [``petal_opposed,``after_marker_in_residual,``overlap_shorter_for_exhibited_row,
      ``exposed_petal_residual,``mixed_overlap_barrier] do
    unless (← Lean.collectAxioms d).all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {d}"
end AK3.ESymbolic.Overlap
