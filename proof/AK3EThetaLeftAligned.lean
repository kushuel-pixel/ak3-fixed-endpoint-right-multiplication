import AK3EThetaGerms

namespace AK3.ESymbolic.Theta
open Verify.AtomicSemantics (Word)
open FreeGroup (mk IsCyclicallyReduced)
open AK3.ESignedLoops (Signed)
open AK3.Terminal.SPSM.E3Graph

def commonSplit : Word → Word → Word × Word × Word
  | [],w => ([],[],w)
  | w,[] => ([],w,[])
  | x::xs,y::ys => if x=y then
      let (p,a,b):=commonSplit xs ys
      (x::p,a,b)
    else ([],x::xs,y::ys)

theorem commonSplit_exact (A B : Word) :
    let (p,a,b) := commonSplit A B
    A=p++a ∧ B=p++b ∧ (a=[] ∨ b=[] ∨ a.head?≠b.head?) := by
  induction A generalizing B with
  | nil => simp [commonSplit]
  | cons x xs ih =>
    cases B with
    | nil => simp [commonSplit]
    | cons y ys =>
      by_cases eq : x=y
      · subst y
        generalize h : commonSplit xs ys = W
        rcases W with ⟨p,a,b⟩
        have z := ih ys
        rw [h] at z
        obtain ⟨z1,z2,R⟩ := z
        have ex : commonSplit (x::xs) (x::ys)=(x::p,a,b) := by simp [commonSplit,h]
        rw [ex]
        exact ⟨congrArg (List.cons x) z1,congrArg (List.cons x) z2,R⟩
      · simp [commonSplit,eq]

theorem commonSplit_nonempty {A B : Word} (An : A≠[]) (Bn : B≠[])
    (same : A.head?=B.head?) : (commonSplit A B).1≠[] := by
  cases A with
  | nil => exact False.elim (An rfl)
  | cons a A =>
    cases B with
    | nil => exact False.elim (Bn rfl)
    | cons b B =>
      have e : a=b := Option.some.inj same
      subst b
      generalize h : commonSplit A B = W
      rcases W with ⟨p,x,y⟩
      simp [commonSplit,h]

theorem rest_last {p a : Word} (ne : a≠[]) : (p++a).getLast?=a.getLast? := by
  rw [List.getLast?_append,List.getLast?_eq_some_getLast ne]
  rfl

theorem prefix_aligned {p a : Word} :
    p.take (p++a).length=(p++a).take p.length := by
  rw [List.take_left,List.take_of_length_le (by simp)]

theorem residual_ne {f z u v row p a l r}
    (hs : Mixed.Signed f z) (hm : Mixed.other f∈z)
    (hl : z.head?=some (Mixed.main f)) (hr : z.getLast?=some (Mixed.main f))
    (C : (Long.graph (Mixed.tape_legal hs hl hr)).walk u row=some u) (red : IsCyclicallyReduced row)
    (hne : row≠[]) (different : u≠v)
    (P : (Long.graph (Mixed.tape_legal hs hl hr)).walk u p=some l)
    (Q : (Long.graph (Mixed.tape_legal hs hl hr)).walk v p=some r) (E : row=p++a) : a≠[] := by
  have strict := Overlap.exact_overlap_shorter_than_row hs hm hl hr C red hne different P Q
    (by rw [E]; exact prefix_aligned)
  intro az
  rw [E,az,List.append_nil] at strict
  omega

/-- If the preceding germs already differ at a common ambient anchor,
the greedy longest common prefix produces and checks the whole theta
chart whenever the first germs match. No supplied chart is needed. -/
theorem aligned_parted_left_crossing_no_signed {f z A B u v}
    (hs : Mixed.Signed f z) (hm : Mixed.other f∈z)
    (hl : z.head?=some (Mixed.main f)) (hr : z.getLast?=some (Mixed.main f))
    (L : (Long.graph (Mixed.tape_legal hs hl hr)).walk u A=some u)
    (R : (Long.graph (Mixed.tape_legal hs hl hr)).walk v B=some v)
    (lred : IsCyclicallyReduced A) (rred : IsCyclicallyReduced B)
    (neA : A≠[]) (neB : B≠[]) (distinct : u≠v)
    (crosses : Overlap.HasBridge (Mixed.tape_legal hs hl hr) u A)
    (sameFirst : A.head?=B.head?) (differentLast : A.getLast?≠B.getLast?)
    {g c : Verify.F} (M : g∈Subgroup.closure ({mk A,mk B} : Set Verify.F))
    (w : Word) (hn : w≠[]) {σ : Signs} (sg : Signed σ w) :
    (mk w : Verify.F) ≠ c*g*c⁻¹ := by
  generalize E : commonSplit A B = W
  rcases W with ⟨p,a,b⟩
  have h := commonSplit_exact A B
  rw [E] at h
  obtain ⟨aE,bE,cross⟩ := h
  have pn : p≠[] := by simpa only [E] using commonSplit_nonempty neA neB sameFirst
  obtain ⟨u',P,_⟩ := walk_split _ (aE ▸ L)
  obtain ⟨v',Q,_⟩ := walk_split _ (bE ▸ R)
  have an := residual_ne hs hm hl hr L lred neA distinct P Q aE
  have bn := residual_ne hs hm hl hr R rred neB (Ne.symm distinct) Q P bE
  have tailNe : a.getLast?≠b.getLast? := by
    rw [aE,bE,rest_last an,rest_last bn] at differentLast
    exact differentLast
  have headNe := (cross.resolve_left an).resolve_left bn
  have D := admissible_of_maximal_seams pn an bn (aE ▸ lred) (bE ▸ rred) tailNe headNe
  have mem : g∈spliceRows p a b := by simpa only [spliceRows,←aE,←bE] using M
  exact actual_mixed_splice_no_signed hs hm hl hr (aE ▸ L) (bE ▸ R) (aE ▸ lred)
    (aE ▸ neA) (bE ▸ neB) (aE ▸ crosses) distinct P Q D mem w hn sg

open Lean in
run_cmd do
  for d in [``commonSplit_exact,``commonSplit_nonempty,``residual_ne,``aligned_parted_left_crossing_no_signed] do
    unless (← Lean.collectAxioms d).all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {d}"
end AK3.ESymbolic.Theta
