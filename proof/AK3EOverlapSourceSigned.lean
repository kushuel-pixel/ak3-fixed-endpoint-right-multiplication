import AK3EOverlapResidual
import AK3ESignedLoopsCore

namespace AK3.ESymbolic.Overlap
open Verify.AtomicSemantics (Letter Word)
open AK3.Terminal.SPSM.E3Graph
open Long
open AK3.ESignedLoops

def rankChart (b c : Bool) (u : Fin 22) : Nat :=
  (((if b then
      if c then #[3,2,4,5,6,7,6,5,4,5,6,7,6,5,4,3,2,0,1,2,3,4]
      else #[7,6,5,4,2,3,4,5,6,0,1,2,3,4,5,6,7,6,5,4,3,2]
    else if c then #[2,4,5,6,7,6,5,4,3,7,6,5,4,3,2,1,0,2,3,4,5,6]
    else #[6,7,6,5,4,2,3,4,5,2,1,0,2,3,4,5,6,7,6,5,4,3])[u.val]?).getD 0)

def chooseSigns (b c : Bool) : Fin 2 → Bool := fun i => if i=0 then b else c
def petalRank (σ : Fin 2 → Bool) (u : Fin 22) : Nat := rankChart (σ 0) (σ 1) u

theorem rankChart_step : ∀ b c s t (a : Letter), a.2=chooseSigns b c a.1 →
    petal s a=some t → rankChart b c s < rankChart b c t := by decide +kernel

theorem chooseSigns_exact (σ : Fin 2 → Bool) : chooseSigns (σ 0) (σ 1)=σ := by
  funext i
  fin_cases i <;> rfl

def increments (σ : Fin 2 → Bool) (L : Nat→Letter) : Nat→Int
  | 0 => 0
  | i+1 => increments σ L i + if (L i).2=σ (L i).1 then 1 else -1

def rank (σ : Fin 2 → Bool) (n : Nat) (L : Nat→Letter) : V→Int
  | .inl u => if pside u then
      increments σ L n+(petalRank σ u : Int)-petalRank σ 9
    else (petalRank σ u : Int)-petalRank σ 0
  | .inr i => increments σ L i

theorem rank_coord {σ n L i} (_hn : 0<n) :
    rank σ n L (pos n i)=increments σ L i := by
  by_cases h0 : i=0
  · subst i
    have h : pside 0=false := rfl
    simp [pos,rank,h,increments]
  · by_cases hv : i=n
    · subst i
      have h : pside 9=true := rfl
      simp [pos,rank,h,show n≠0 by omega]
    · simp [pos,rank,h0,hv]

theorem rank_step {σ n L u v a} (h : Step n L u a v) (hs : a.2=σ a.1) :
    rank σ n L u < rank σ n L v := by
  rcases step_cases h with ⟨s,t,rfl,rfl,E⟩ | ⟨i,hi,rfl,rfl,rfl⟩ | ⟨i,hi,rfl,rfl,rfl⟩
  · have z := petal_side_check s a t E
    have h' := rankChart_step (σ 0) (σ 1) s t a (by rwa [chooseSigns_exact]) E
    have ht : petalRank σ s < petalRank σ t := h'
    change (if pside s then _ else _) < (if pside t then _ else _)
    rw [z]
    split <;> omega
  · rw [rank_coord (by omega),rank_coord (by omega)]
    simp [increments,hs]
  · rw [rank_coord (by omega),rank_coord (by omega)]
    have neg : (L i).2≠σ (L i).1 := by
      intro e
      change (!(L i).2)=σ (L i).1 at hs
      rw [←e] at hs
      have neq : ∀ b : Bool, (!b) ≠ b := by decide +kernel
      exact neq _ hs
    simp [increments,neg]

theorem rank_walk {σ n L u v w} (W : Walk (Step n L) u w v) (hs : Signed σ w) :
    rank σ n L u + w.length ≤ rank σ n L v := by
  induction W with
  | nil => simp
  | cons E H ih =>
    have e := rank_step E (hs _ List.mem_cons_self)
    have ta := ih (fun a ha => hs a (.tail _ ha))
    simp only [List.length_cons, Nat.cast_add]
    omega

theorem actual_long_noSigned {f n L} (hL : Legal f n L) : NoSignedLoops (graph hL) := by
  intro σ u w nonempty signed H
  have e := rank_walk (asWalk hL H) signed
  have length := List.length_pos_iff.mpr nonempty
  omega

open Lean in
run_cmd do
  for d in [``rankChart_step,``rank_step,``rank_walk,``actual_long_noSigned] do
    unless (← Lean.collectAxioms d).all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {d}"
end AK3.ESymbolic.Overlap
