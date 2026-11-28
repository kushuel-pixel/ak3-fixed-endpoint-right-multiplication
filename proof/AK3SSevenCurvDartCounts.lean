import Mathlib.Algebra.BigOperators.Fin
import AK3SSevenCurvDartFaces

namespace AK3.SSeven.Curvature
open scoped BigOperators

theorem interval_mass_sum {D : Type} [Fintype D] {S : DartPerms D} {R : Retains S}
    [Fintype (KeptDart R)] (F : FirstReturns R) (C : S.Connected) (K : ∃ d,R.keep d)
    (m : D→Int) :
    (∑ a : KeptDart R, ∑ i : Fin (F.len a), m (alongDarts S a.val i.val)) = ∑ d,m d := by
  classical
  have H := (F.partition C K).sum_comp m
  rw [Fintype.sum_sigma] at H
  exact H

theorem paired_endpoint_sum {D : Type} {S : DartPerms D} {R : Retains S}
    [Fintype (KeptDart R)] (F : FirstReturns R) (L A : KeptDart R→Int) :
    Finset.univ.sum (fun d : KeptDart R => L d+A (F.reverse d)) = Finset.univ.sum (fun d : KeptDart R => L d+A d) := by
  classical
  simp only [Finset.sum_add_distrib]
  exact congrArg ((Finset.univ.sum L)+·) (Equiv.sum_comp F.edgePerm A)

theorem occurrence_mass_preserved {D : Type} [Fintype D] {S : DartPerms D} {R : Retains S}
    [Fintype (KeptDart R)] (F : FirstReturns R) (C : S.Connected) (K : ∃ d,R.keep d)
    (m : D→Int) (L A : KeptDart R→Int)
    (endpoint : ∀ d, L d+A d=∑ i : Fin (F.len d),m (alongDarts S d.val i.val)) :
    Finset.univ.sum (fun d : KeptDart R => L d+A (F.reverse d)) = Finset.univ.sum m := by
  rw [paired_endpoint_sum F L A]
  simp only [endpoint]
  exact interval_mass_sum F C K m

/-- Integer count identity once vertex labels and the original degree sum
are supplied.  The vertex permutation itself has already been preserved by
the dart compression. -/
theorem suppression_counts {V : Type} [Fintype V] [DecidableEq V] (keep : Finset V)
    (deg : V→Int) (E F : Int) (D : (∑ v,deg v)=2*E) (H : ∀ v, v∉keep→deg v=2) :
    let drop := Finset.univ \ keep
    keep.sum deg=2*(E-(drop.card:Int)) ∧
      (keep.card:Int)-(E-(drop.card:Int))+F=(Fintype.card V:Int)-E+F := by
  let drop := Finset.univ \ keep
  change keep.sum deg=2*(E-(drop.card:Int)) ∧
    (keep.card:Int)-(E-(drop.card:Int))+F=(Fintype.card V:Int)-E+F
  have A : drop.sum deg+keep.sum deg=2*E :=
    (Finset.sum_sdiff (f:=deg) (Finset.subset_univ keep)).trans D
  have B : drop.sum deg=(drop.card:Int)*2 := by
    calc
      drop.sum deg=drop.sum (fun _=> (2:Int)) := by
        apply Finset.sum_congr rfl
        intro d hd
        exact H d (Finset.mem_sdiff.mp hd).2
      _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul]
  have C : drop.card+keep.card=Fintype.card V := by
    have p := Finset.card_sdiff_add_card (Finset.univ : Finset V) keep
    rw [Finset.union_eq_left.mpr (Finset.subset_univ keep),Finset.card_univ] at p
    exact p
  have C' : (drop.card:Int)+(keep.card:Int)=Fintype.card V := by exact_mod_cast C
  constructor <;> omega

end AK3.SSeven.Curvature
