import AK3EOverlapExposedCircuits
namespace AK3.ESymbolic.Overlap
open Verify.AtomicSemantics (Letter Word)
open AK3.Terminal.SPSM.E3Graph
open Long

def nextOK (u : Fin 22) (last a : Letter) : Bool :=
  (List.finRange 2).all (fun g => [false,true].all fun b =>
    decide ((g,b)≠flip last → (petal u (g,b)).isSome=true → (g,b)=a))

def checkTail (root : Fin 22) (prev : Letter) (u : Fin 22) : Word→Bool
  | [] => decide (u=root)
  | a::w => match petal u a with
    | none => false
    | some v => decide (u≠root) && nextOK u prev a && checkTail root a v w

def firstCheck (root : Fin 22) (sg : Bool) : Bool :=
  match Short.period root sg with
  | [] => false
  | a::w => match petal root a with
    | none => false
    | some v => checkTail root a v w

theorem exact_orbit_checks : ∀ root sg, firstCheck root sg=true := by decide +kernel

theorem exact_first_options : ∀ (r : Fin 22) (a : Letter),
    (petal r a).isSome=true →
    (Short.period r false).head?=some a ∨ (Short.period r true).head?=some a := by
  decide +kernel

theorem nextOK_sound {u prev a b t} (h : nextOK u prev a=true)
    (ne : b≠flip prev) (step : petal u b=some t) : b=a := by
  obtain ⟨g,d⟩ := b
  have h1 := List.all_eq_true.mp h g (List.mem_finRange g)
  have haveB : d∈[false,true] := by cases d <;> decide
  exact of_decide_eq_true (List.all_eq_true.mp h1 d haveB) ne (by simp [step])

/-- The reference orbit runs once. At each intermediate vertex only
the reference next letter can be read without immediately reversing. -/
theorem compare_reference {R : V→Letter→V→Prop} {root s t prev ref w}
    (edges : ∀ p b q, p≠root → pside p=pside root → R (.inl p) b q →
      ∃ j : Fin 22, q=.inl j ∧ petal p b=some j)
    (side : pside s=pside root) (h : checkTail root prev s ref=true)
    (P : Walk R (.inl s) w t) (reduced : NoBack (prev::w)) :
    (∃ q, w=ref++q ∧ Walk R (.inl root) q t) ∨
    (∃ j, t=.inl j ∧ j≠root ∧ pside j=pside root) := by
  induction ref generalizing prev s w with
  | nil =>
    have hs : s=root := of_decide_eq_true h
    subst s
    exact Or.inl ⟨w,rfl,P⟩
  | cons a ref ih =>
    cases e : petal s a with
    | none => simp [checkTail,e] at h
    | some j =>
      simp only [checkTail,e,Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨hne,unique⟩,remaining⟩ := h
      cases w with
      | nil =>
        have eq : (Sum.inl s : V)=t := by cases P; rfl
        exact Or.inr ⟨s,eq.symm,hne,side⟩
      | cons b w =>
        cases P with
        | cons first tail =>
          obtain ⟨k,ek,hk⟩ := edges s b _ hne side first
          have ea := nextOK_sound unique (noBack_pair reduced) hk
          subst b
          rw [e] at hk
          obtain rfl := Option.some.inj hk
          have side' := (petal_side_check _ _ _ e).symm.trans side
          rcases ih side' remaining (by rw [←ek]; exact tail) (noBack_tail reduced) with
            ⟨q,hq,T⟩ | K
          · exact Or.inl ⟨q,by simp [hq],T⟩
          · exact Or.inr K

theorem after_first_petal {R : V→Letter→V→Prop} {root j t a w}
    (edges : ∀ p b q, p≠root → pside p=pside root → R (.inl p) b q →
      ∃ k : Fin 22, q=.inl k ∧ petal p b=some k)
    (F : petal root a=some j) (P : Walk R (.inl j) w t) (hn : NoBack (a::w)) :
    (∃ sg q, a::w=Short.period root sg++q ∧ Walk R (.inl root) q t) ∨
    (∃ k, t=.inl k ∧ k≠root ∧ pside k=pside root) := by
  have ha := exact_first_options root a (by simp [F])
  have one : ∀ sg, (Short.period root sg).head?=some a →
      (∃ sg q, a::w=Short.period root sg++q ∧ Walk R (.inl root) q t) ∨
      (∃ k, t=.inl k ∧ k≠root ∧ pside k=pside root) := by
    intro sg Ha
    have hc := exact_orbit_checks root sg
    cases hr : Short.period root sg with
    | nil => simp [hr] at Ha
    | cons b w' =>
      have he : b=a := by simpa [hr] using Ha
      subst b
      have tail : checkTail root a j w'=true := by simpa [firstCheck,hr,F] using hc
      have compare := compare_reference edges (petal_side_check root a j F).symm tail P hn
      rcases compare with ⟨q,E,La⟩ | H
      · exact Or.inl ⟨sg,q,by rw [hr,E];rfl,La⟩
      · exact Or.inr H
  exact ha.elim (one false) (one true)

theorem closed_petal_period {r w} (H : Walk PetalStep (.inl r) w (.inl r))
    (hn : w≠[]) (red : NoBack w) :
    ∃ sg k, w=Short.period r sg++k ∧ Walk PetalStep (.inl r) k (.inl r) := by
  cases w with
  | nil => exact False.elim (hn rfl)
  | cons a w =>
    cases H with
    | cons T W =>
      obtain ⟨s,j,e,ej,F⟩ := T
      have ee := Sum.inl.inj e
      subst s
      have R := after_first_petal (R:=PetalStep)
        (fun p b q _ _ k => by
          obtain ⟨p',q',eq,e',Z⟩ := k
          have h := Sum.inl.inj eq
          subst p'
          exact ⟨q',e',Z⟩)
        F (by rw [←ej]; exact W) red
      rcases R with A | ⟨k,eq,ne,_⟩
      · exact A
      · exact False.elim (ne (Sum.inl.inj eq).symm)

open Lean in
run_cmd do
  for d in [``exact_orbit_checks,``compare_reference,``after_first_petal,``closed_petal_period] do
    unless (← Lean.collectAxioms d).all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {d}"
end AK3.ESymbolic.Overlap
