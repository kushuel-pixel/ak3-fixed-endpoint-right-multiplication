import AK3EAxisCrossingPlacement

namespace AK3.ESymbolic.Axis
open Verify.AtomicSemantics (Word Letter)
open AK3.Terminal.SPSM.E3Graph
open AK3.ESymbolic.Long (V Walk PetalStep NoBack)

def laps (w : Word) : Nat→Word
  | 0 => []
  | n+1 => w++laps w n

theorem period_nonempty : ∀ r b, Short.period r b ≠ [] := by decide +kernel

theorem period_head_ne : ∀ r, (Short.period r false).head? ≠ (Short.period r true).head? := by decide +kernel

theorem period_seam_inverse : ∀ r b a,
    (Short.period r b).getLast?=some a → (Short.period r (!b)).head?=some (flip a) := by
  decide +kernel

theorem periods_single_direction {r sg k}
    (H : Walk PetalStep (.inl r) k (.inl r)) (hn : k≠[]) (red : NoBack k)
    (head : k.head?=(Short.period r sg).head?) :
    ∃ n : Nat, 0<n ∧ k=laps (Short.period r sg) n := by
  obtain ⟨b,t,E,T⟩ := Overlap.closed_petal_period H hn red
  have eh : (Short.period r b).head?=(Short.period r sg).head? := by
    simpa [E,List.head?_append,List.head?_eq_some_head (period_nonempty r b)] using head
  have eq : b=sg := by
    cases b <;> cases sg
    · rfl
    · exact False.elim (period_head_ne r eh)
    · exact False.elim (period_head_ne r eh.symm)
    · rfl
  subst b
  by_cases z : t=[]
  · subst t
    exact ⟨1,by omega,by simpa [laps] using E⟩
  · have joined := List.isChain_append.mp (E ▸ red)
    have rt : NoBack t := joined.2.1
    obtain ⟨d,h,F,_⟩ := Overlap.closed_petal_period T z rt
    have hb : d=sg := by
      by_contra no
      have opp : d= !sg := by cases d <;> cases sg <;> simp_all
      have Al := List.getLast?_eq_some_getLast (period_nonempty r sg)
      have Bl := period_seam_inverse r sg _ Al
      have Ht : t.head?=some (flip ((Short.period r sg).getLast (period_nonempty r sg))) := by
        rw [F,List.head?_append,opp,Bl]
        rfl
      let a := (Short.period r sg).getLast (period_nonempty r sg)
      have ne := joined.2.2 a (by rw [Al]; rfl) (flip a) (by rw [Ht]; rfl)
      exact ne rfl
    have headt : t.head?=(Short.period r sg).head? := by
      rw [F,hb,List.head?_append,List.head?_eq_some_head (period_nonempty r sg)]
      rfl
    obtain ⟨n,pos,N⟩ := periods_single_direction T z rt headt
    exact ⟨n+1,by omega,by simpa [laps,N] using E⟩
termination_by k.length
decreasing_by
  rw [E,List.length_append]
  have p := List.length_pos_iff.mpr (period_nonempty r sg)
  omega

theorem closed_petal_laps {r k} (H : Walk PetalStep (.inl r) k (.inl r))
    (hn : k≠[]) (red : NoBack k) :
    ∃ sg n, 0<n ∧ k=laps (Short.period r sg) n := by
  obtain ⟨sg,t,E,_⟩ := Overlap.closed_petal_period H hn red
  have hd : k.head?=(Short.period r sg).head? := by
    rw [E,List.head?_append,List.head?_eq_some_head (period_nonempty r sg)]
    rfl
  obtain ⟨n,N,M⟩ := periods_single_direction H hn red hd
  exact ⟨sg,n,N,M⟩

theorem noncrossing_laps {f z} {hL : Long.Legal (Mixed.family f) z.length (Mixed.tape f z)}
    (U : CyclicRead (Long.graph hL)) (H : ¬Overlap.HasBridge hL U.vertex U.word) :
    ∃ r sg n, U.vertex=.inl r ∧ 0<n ∧ U.word=laps (Short.period r sg) n := by
  rcases Overlap.step_track_split (Long.asWalk hL U.path) with P | ⟨p,a,q,s,t,d,E,A,B,C⟩
  · obtain ⟨r,_,Eq,_⟩ := Mixed.petal_walk_ends P U.nonempty
    have R := Eq ▸ P
    obtain ⟨sg,n,N,M⟩ := closed_petal_laps R U.nonempty (Overlap.noBack_of_reduced U.reduced.1)
    exact ⟨r,sg,n,Eq,N,M⟩
  · exact False.elim (H ⟨p,a,q,s,t,d,E,Overlap.track_to_walk hL A,B,Overlap.track_to_walk hL C⟩)

theorem laps_value (w : Word) (n : Nat) : (FreeGroup.mk (laps w n) : Verify.F)=(FreeGroup.mk w)^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [laps,←FreeGroup.mul_mk,ih,pow_succ']

open Lean in
run_cmd do
  for d in [``period_seam_inverse,``periods_single_direction,``closed_petal_laps,``noncrossing_laps,``laps_value] do
    unless (← Lean.collectAxioms d).all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {d}"
end AK3.ESymbolic.Axis
