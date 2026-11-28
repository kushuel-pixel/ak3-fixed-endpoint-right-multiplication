import ExactPrune
import EmptyOrbits

namespace AK3.SSeven.FreeCap.SlotPrune
open Equiv SewnCount
variable {D : Type} [Finite D] (p : Perm D) (K : D → Prop)

abbrev rep (x : D) : Orbits p := Quotient.mk _ x
abbrev Lost := {o : Orbits p // ¬Hits p K o}

theorem miss_iff {x : D} : Miss p K x ↔ ¬Hits p K (rep p x) := by
  constructor
  · intro m h
    obtain ⟨y,eq⟩ := h
    have t : p.SameCycle y.val x := Quotient.exact eq
    obtain ⟨n,_,e⟩ := t.symm.exists_pow_eq'
    exact m n (e.symm ▸ y.property)
  · intro h n hn
    apply h
    exact ⟨⟨(p^n) x,hn⟩,Quotient.sound ⟨-(n:ℤ),by rw [zpow_neg,zpow_natCast]; simp⟩⟩

theorem orbit_card_split :
    Nat.card (Orbits p) = Nat.card (Orbits (prune p K)) + Nat.card (Lost p K) := by
  classical
  have e := (Equiv.sumCompl (Hits p K)).symm
  rw [Nat.card_congr e,Nat.card_sum,←Nat.card_congr (retainedOrbitEquiv p K)]

variable (A : Perm D) (fixed : ∀ x, ¬K x → A x=x)

noncomputable def pushLost (o : Lost p K) : Lost (p*A) K := by
  let x := Quotient.out o.val
  have eq : rep p x=o.val := Quotient.out_eq _
  have m : Miss p K x := (miss_iff p K).mpr (eq.symm ▸ o.property)
  exact ⟨rep (p*A) x,(miss_iff (p*A) K).mp ((misses_same p A K fixed).mp m)⟩

theorem pushLost_rep {x : D} (m : Miss p K x) :
    (pushLost p K A fixed ⟨rep p x,(miss_iff p K).mp m⟩).val=rep (p*A) x := by
  apply Quotient.sound
  exact ((missing_cycle_same p A K fixed m).mp
    (Quotient.exact (Quotient.out_eq (rep p x))).symm).symm

theorem pushLost_inj : Function.Injective (pushLost p K A fixed) := by
  intro a b e
  obtain ⟨a,ha⟩ := a
  obtain ⟨b,hb⟩ := b
  induction a using Quotient.inductionOn with
  | _ x =>
    induction b using Quotient.inductionOn with
    | _ y =>
      have mx := (miss_iff p K).mpr ha
      have my := (miss_iff p K).mpr hb
      have g := congrArg Subtype.val e
      rw [pushLost_rep p K A fixed mx,pushLost_rep p K A fixed my] at g
      exact Subtype.ext (Quotient.sound ((missing_cycle_same p A K fixed mx).mpr (Quotient.exact g)))

theorem pushLost_surj : Function.Surjective (pushLost p K A fixed) := by
  rintro ⟨o,h⟩
  induction o using Quotient.inductionOn with
  | _ x =>
    have m := (misses_same p A K fixed).mpr ((miss_iff (p*A) K).mpr h)
    exact ⟨⟨rep p x,(miss_iff p K).mp m⟩,Subtype.ext (pushLost_rep p K A fixed m)⟩

include fixed in
theorem lost_card_same : Nat.card (Lost p K)=Nat.card (Lost (p*A) K) :=
  Nat.card_congr (Equiv.ofBijective _ ⟨pushLost_inj p K A fixed,pushLost_surj p K A fixed⟩)

#print axioms orbit_card_split
#print axioms lost_card_same
end AK3.SSeven.FreeCap.SlotPrune
