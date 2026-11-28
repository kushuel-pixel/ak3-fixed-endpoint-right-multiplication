import AK3RestartUnitWindow0
import AK3RestartUnitWindow1
import AK3RestartUnitWindow2
import AK3RestartSlotSemanticsComplete
import Mathlib.Tactic.Ring

namespace AK3.RestartSlots

/-- Integer combinations of the three pushed seed vectors. -/
def InIntegerSeedSpan (edge : List Nat) (v : Fin 8 → Int) : Prop :=
  ∃ a b c : Int, ∀ k : Fin 8, a * pushed edge seedU k +
    b * pushed edge seedV k + c * pushed edge seedW k = v k

private theorem coordinateTotal_mix (u v w : Fin 8 → Int) (a b c : Int) :
    coordinateTotal (fun k => a * u k + b * v k + c * w k) =
      a * coordinateTotal u + b * coordinateTotal v + c * coordinateTotal w := by
  unfold coordinateTotal dot
  ring

/-- Integer normalization comes from the actual coordinate totals, not a modular assumption. -/
theorem coeffs_sum_one {edge : List Nat} {k : Fin 8} {a b c : Int}
    (hs : seedTotalsOK edge = true)
    (hc : ∀ i : Fin 8,
      a * pushed edge seedU i + b * pushed edge seedV i + c * pushed edge seedW i = unitVec k.val i) :
    a + b + c = 1 := by
  have u : coordinateTotal (pushed edge seedU) = 1 ∧
      coordinateTotal (pushed edge seedV) = 1 ∧ coordinateTotal (pushed edge seedW) = 1 :=
    of_decide_eq_true hs
  have tot := congrArg coordinateTotal (funext hc)
  simpa only [coordinateTotal_mix,u.1,u.2.1,u.2.2,mul_one,unitVec_total] using tot

/-- A genuine integer unit equation supplies an actual candidate among the 36 normalized residue pairs. -/
theorem matching_residue_of_integer_unit {edge : List Nat} {k : Fin 8} {a b c : Int}
    (hs : seedTotalsOK edge = true)
    (hc : ∀ i : Fin 8,
      a * pushed edge seedU i + b * pushed edge seedV i + c * pushed edge seedW i = unitVec k.val i) :
    ∃ A ∈ List.range 6, ∃ B ∈ List.range 6, modUnitMatch 6 (unitTable edge) k.val A B = true := by
  have norm := coeffs_sum_one hs hc
  let A := (a % 6).toNat
  let B := (b % 6).toNat
  have az : 0 ≤ a % 6 := Int.emod_nonneg a (by decide)
  have bz : 0 ≤ b % 6 := Int.emod_nonneg b (by decide)
  have al : a % 6 < 6 := Int.emod_lt_of_pos a (by decide)
  have bl : b % 6 < 6 := Int.emod_lt_of_pos b (by decide)
  have am : A ∈ List.range 6 := List.mem_range.mpr (by dsimp [A]; omega)
  have bm : B ∈ List.range 6 := List.mem_range.mpr (by dsimp [B]; omega)
  have eA : (A : Int) = a % 6 := Int.toNat_of_nonneg az
  have eB : (B : Int) = b % 6 := Int.toNat_of_nonneg bz
  have hA : Int.ModEq 6 (A : Int) a := by rw [eA]; exact Int.mod_modEq a 6
  have hB : Int.ModEq 6 (B : Int) b := by rw [eB]; exact Int.mod_modEq b 6
  have hC : Int.ModEq 6 (1 - (A : Int) - (B : Int)) c := by
    have h := ((Int.ModEq.refl (n := 6) 1).sub hA).sub hB
    rwa [show 1-a-b = c by omega] at h
  refine ⟨A,am,B,bm,?_⟩
  apply List.all_eq_true.mpr
  intro r hr
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
  apply decide_eq_true
  have hh := ((hA.mul_right (pushed edge seedU i)).add (hB.mul_right
    (pushed edge seedV i))).add (hC.mul_right (pushed edge seedW i))
  rwa [hc i] at hh

private theorem no_int_unit_at_rep {edge : List Nat} {r : Nat} {k : Fin 8}
    (hr : r ∈ representativeBands edge) (ht : tag edge r = k.val)
    (check : unitFoldCertificate edge = true) : ¬ InIntegerSeedSpan edge (unitVec k.val) := by
  obtain ⟨hTotals,hSkip⟩ := Bool.and_eq_true_iff.mp check
  rintro ⟨a,b,c,h⟩
  obtain ⟨A,am,B,bm,hw⟩ := matching_residue_of_integer_unit hTotals h
  have atR := (List.all_eq_true.mp hSkip) r hr
  have aa := (List.all_eq_true.mp atR) A am
  have bb := (List.all_eq_true.mp aa) B bm
  rw [ht,hw] at bb
  exact Bool.noConfusion bb

private theorem at_unused (edge : List Nat) (chain : List Int) (k : Fin 8)
    (he : ∀ b < 8, tag edge b ≠ k.val) : pushed edge chain k = 0 := by
  let f (v : Int) (i : Nat) := v + if tag edge i = k.val then chain[i]?.getD 0 else 0
  have aux : ∀ l : List Nat, ∀ z : Int, (∀ i ∈ l, i < 8) → l.foldl f z = z := by
    intro l
    induction l with
    | nil => intro z _; rfl
    | cons i l ih =>
      intro z h
      have hn := he i (h i List.mem_cons_self)
      have ht : ∀ j ∈ l, j < 8 := fun j hm => h j (List.mem_cons_of_mem _ hm)
      simp only [List.foldl_cons,f,hn,ite_false,add_zero]
      exact ih z ht
  exact aux (List.range 8) 0 (fun _ h => List.mem_range.mp h)

/-- Unit rejection includes unused coordinates, because all projected seeds vanish there. -/
theorem no_integer_unit_of_certificate {edge : List Nat} (check : unitFoldCertificate edge = true)
    (k : Fin 8) : ¬ InIntegerSeedSpan edge (unitVec k.val) := by
  by_cases seen : ∃ j < 8, tag edge j = k.val
  · obtain ⟨j,jb,je⟩ := seen
    obtain ⟨r,hr,e⟩ := representativeForBand edge j jb
    exact no_int_unit_at_rep hr (e.trans je) check
  · have hne : ∀ i < 8, tag edge i ≠ k.val := fun i ib h => seen ⟨i,ib,h⟩
    rintro ⟨a,b,c,eq⟩
    have hk := eq k
    have hu : unitVec k.val k = 1 := by simp [unitVec]
    simp only [at_unused edge _ k hne,mul_zero,add_zero,hu] at hk
    exact (by decide : (0 : Int) ≠ 1) hk

private theorem bind_all {α : Type} {l r : List α} {f : α → Bool}
    (a : l.all f = true) (b : r.all f = true) : (l ++ r).all f = true := by
  simp only [List.all_append,a,b,Bool.and_self]

theorem unit_targets_count :
    ((allPartitions.filter baseSlotPass).map (fun p => (representativeBands p).length)).sum = 136 :=
  (congrArg (fun pp : List (List Nat) => (pp.map (fun p => (representativeBands p).length)).sum)
    base_scan_exact).trans (by decide +kernel)

theorem all_unit_folds_checked : (allPartitions.filter baseSlotPass).all unitFoldCertificate = true :=
  (congrArg (fun pp => pp.all unitFoldCertificate) base_scan_exact).trans
    (bind_all checkedUnitFolds0 (bind_all checkedUnitFolds1 checkedUnitFolds2))

theorem canonical_base_no_integer_unit {edge : List Nat}
    (l : edge.length = 8) (rg : Rgs 0 edge) (hb : baseSlotPass edge = true)
    (k : Fin 8) : ¬ InIntegerSeedSpan edge (unitVec k.val) := by
  have h : edge ∈ allPartitions.filter baseSlotPass := List.mem_filter.mpr
    ⟨enumRgs_exact.mpr ⟨l,rg⟩,hb⟩
  exact no_integer_unit_of_certificate ((List.all_eq_true.mp all_unit_folds_checked) edge h) k

theorem abstractSlots_no_integer_unit {edge : List Nat} {line : Nat → Nat} {f3 f4 : Nat → Int}
    (l : edge.length = 8) (rg : Rgs 0 edge)
    (po : PortModel 3 0 edge line f3) (pi : PortModel 4 1 edge line f4)
    (k : Fin 8) : ¬ InIntegerSeedSpan edge (unitVec k.val) :=
  canonical_base_no_integer_unit l rg (baseSlotPass_sound po pi) k

open Lean in
run_cmd do
  for n in [``coeffs_sum_one,``matching_residue_of_integer_unit,``unit_targets_count,``all_unit_folds_checked,
             ``canonical_base_no_integer_unit,``abstractSlots_no_integer_unit] do
    let used ← Lean.collectAxioms n
    unless used.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartSlots
