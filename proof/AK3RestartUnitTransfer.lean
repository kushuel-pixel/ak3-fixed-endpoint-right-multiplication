import AK3RestartUnitComplete
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Finsupp.SMul
import Mathlib.Algebra.Order.Ring.Int

namespace AK3.RestartUnitTransfer
open AK3.RestartSlots
noncomputable section

private def mark (p : List ℕ) (i : ℕ) (k : Fin 8) : ℤ := if tag p i = k.val then 1 else 0

private theorem neg_mark (P : Prop) [Decidable P] :
    (if P then (-1:ℤ) else 0) = -(if P then 1 else 0) := by
  split
  · decide
  · decide

private theorem pushU (p : List ℕ) (k : Fin 8) :
    pushed p seedU k = mark p 1 k + mark p 2 k - mark p 3 k := by
  change (0:ℤ) + (if tag p 0 = k.val then (0:ℤ) else 0)
    + (if tag p 1 = k.val then (1:ℤ) else 0)
    + (if tag p 2 = k.val then (1:ℤ) else 0)
    + (if tag p 3 = k.val then (-1:ℤ) else 0)
    + (if tag p 4 = k.val then (0:ℤ) else 0)
    + (if tag p 5 = k.val then (0:ℤ) else 0)
    + (if tag p 6 = k.val then (0:ℤ) else 0)
    + (if tag p 7 = k.val then (0:ℤ) else 0) = _
  simp only [mark, ite_self, zero_add, add_zero, neg_mark, sub_eq_add_neg]

private theorem pushV (p : List ℕ) (k : Fin 8) :
    pushed p seedV k = -mark p 0 k + mark p 4 k + mark p 5 k := by
  change (0:ℤ) + (if tag p 0 = k.val then (-1:ℤ) else 0)
    + (if tag p 1 = k.val then (0:ℤ) else 0)
    + (if tag p 2 = k.val then (0:ℤ) else 0)
    + (if tag p 3 = k.val then (0:ℤ) else 0)
    + (if tag p 4 = k.val then (1:ℤ) else 0)
    + (if tag p 5 = k.val then (1:ℤ) else 0)
    + (if tag p 6 = k.val then (0:ℤ) else 0)
    + (if tag p 7 = k.val then (0:ℤ) else 0) = _
  simp only [mark, ite_self, zero_add, add_zero, neg_mark]

private theorem pushW (p : List ℕ) (k : Fin 8) :
    pushed p seedW k = -mark p 1 k + mark p 6 k + mark p 7 k := by
  change (0:ℤ) + (if tag p 0 = k.val then (0:ℤ) else 0)
    + (if tag p 1 = k.val then (-1:ℤ) else 0)
    + (if tag p 2 = k.val then (0:ℤ) else 0)
    + (if tag p 3 = k.val then (0:ℤ) else 0)
    + (if tag p 4 = k.val then (0:ℤ) else 0)
    + (if tag p 5 = k.val then (0:ℤ) else 0)
    + (if tag p 6 = k.val then (1:ℤ) else 0)
    + (if tag p 7 = k.val then (1:ℤ) else 0) = _
  simp only [mark, ite_self, zero_add, add_zero, neg_mark]

private theorem rgs_label_lt {m : ℕ} {xs : List ℕ} (hr : Rgs m xs) {a : ℕ} (ha : a∈xs) :
    a < m+xs.length := by
  induction hr with
  | nil => exact False.elim (List.not_mem_nil ha)
  | @cons m b xs hb ht ih =>
    rw [List.mem_cons] at ha
    simp only [List.length_cons]
    rcases ha with rfl | hs
    · omega
    · have hh := ih hs
      have mm : max m (b+1) ≤ m+1 := max_le (by omega) (by omega)
      omega

private theorem tag_lt (p : List ℕ) (hl : p.length=8) (hr : Rgs 0 p) (i : Fin 8) :
    tag p i.val < 8 := by
  have h : i.val < p.length := by rw [hl]; exact i.isLt
  have ee : p[i.val]? = some p[i.val] := List.getElem?_eq_getElem h
  have hm : tag p i.val ∈ p := by
    unfold tag
    rw [ee]
    exact List.getElem_mem _
  have hh := rgs_label_lt hr hm
  simpa only [Nat.zero_add,hl] using hh

variable {E : Type}

def basis (e : E) : E →₀ ℤ := Finsupp.single e 1

def actualU (edges : Fin 8 → E) := basis (edges 1) + basis (edges 2) - basis (edges 3)
def actualV (edges : Fin 8 → E) := -basis (edges 0) + basis (edges 4) + basis (edges 5)
def actualW (edges : Fin 8 → E) := -basis (edges 1) + basis (edges 6) + basis (edges 7)

private theorem basis_eval (p : List ℕ) (edges : Fin 8 → E)
    (he : ∀ i j : Fin 8, tag p i.val = tag p j.val ↔ edges i=edges j)
    (i j k : Fin 8) (hj : tag p j.val=k.val) :
    basis (edges i) (edges j) = mark p i.val k := by
  classical
  unfold basis mark
  rw [Finsupp.single_apply,← he i j,hj]
  by_cases hh : tag p i.val=k.val
  · simp only [ite_eq_left hh]
  · simp only [ite_eq_right hh]

private theorem edge_eval (p : List ℕ) (edges : Fin 8 → E)
    (he : ∀ i j : Fin 8, tag p i.val = tag p j.val ↔ edges i=edges j)
    (j k : Fin 8) (hj : tag p j.val=k.val) :
    actualU edges (edges j)=pushed p seedU k ∧
    actualV edges (edges j)=pushed p seedV k ∧
    actualW edges (edges j)=pushed p seedW k := by
  constructor
  · simp only [actualU,Finsupp.add_apply,Finsupp.sub_apply,
      basis_eval p edges he _ j k hj,pushU]
    rfl
  constructor
  · simp only [actualV,Finsupp.add_apply,Finsupp.neg_apply,
      basis_eval p edges he _ j k hj,pushV]
    rfl
  · simp only [actualW,Finsupp.add_apply,Finsupp.neg_apply,
      basis_eval p edges he _ j k hj,pushW]
    rfl

private theorem unit_supported (edges : Fin 8 → E) (a b c : ℤ) (t : E)
    (h : a • actualU edges + b • actualV edges + c • actualW edges = basis t) :
    ∃ i : Fin 8, edges i=t := by
  classical
  by_contra H
  have zero (i : Fin 8) : basis (edges i) t = 0 := by
    unfold basis
    rw [Finsupp.single_apply]
    exact ite_eq_right (fun e => H ⟨i,e⟩)
  have eq := congrArg (fun f : E →₀ ℤ => f t) h
  simp only [actualU,actualV,actualW,Finsupp.add_apply,Finsupp.neg_apply,Finsupp.sub_apply,
    Finsupp.smul_apply,zero,add_zero,sub_zero,neg_zero,smul_zero,
    show basis t t = 1 from Finsupp.single_eq_same] at eq
  exact (by decide : (0:ℤ) ≠ 1) eq

theorem unit_transfers (p : List ℕ) (hl : p.length=8) (hr : Rgs 0 p)
    (edges : Fin 8 → E) (he : ∀ i j : Fin 8, tag p i.val = tag p j.val ↔ edges i=edges j)
    (a b c : ℤ) (t : E)
    (h : a • actualU edges + b • actualV edges + c • actualW edges = basis t) :
    ∃ k : Fin 8, InIntegerSeedSpan p (unitVec k.val) := by
  classical
  obtain ⟨i,hi⟩ := unit_supported edges a b c t h
  subst t
  let k : Fin 8 := ⟨tag p i.val,tag_lt p hl hr i⟩
  refine ⟨k,a,b,c,?_⟩
  intro j
  by_cases active : ∃ v : Fin 8, tag p v.val=j.val
  · obtain ⟨v,hv⟩ := active
    obtain ⟨hU,hV,hW⟩ := edge_eval p edges he v j hv
    have e := congrArg (fun f : E →₀ ℤ => f (edges v)) h
    simp only [Finsupp.add_apply,Finsupp.smul_apply,Int.zsmul_eq_mul,hU,hV,hW] at e
    rw [basis_eval p edges he i v j hv] at e
    have contra : (tag p i.val = j.val) ↔ (j.val = k.val) := eq_comm
    simpa only [mark,contra,unitVec] using e
  · have zero (v : ℕ) (hv : v<8) : mark p v j = 0 := by
      unfold mark
      exact ite_eq_right (fun e => active ⟨⟨v,hv⟩,e⟩)
    have no : j.val ≠ k.val := fun h => active ⟨i,h.symm⟩
    simp only [pushU,pushV,pushW,zero 0 (by decide),zero 1 (by decide),zero 2 (by decide),zero 3 (by decide),zero 4 (by decide),zero 5 (by decide),zero 6 (by decide),zero 7 (by decide),unitVec,ite_eq_right no,add_zero,sub_zero,neg_zero,mul_zero]

/-- Exact original CP023 no-unit checker, with no replacement arithmetic. -/
theorem canonical_no_actual_unit (p : List ℕ) (hl : p.length=8) (hr : Rgs 0 p)
    (hb : baseSlotPass p = true) (edges : Fin 8 → E)
    (he : ∀ i j : Fin 8, tag p i.val = tag p j.val ↔ edges i=edges j)
    (a b c : ℤ) (t : E) :
    a • actualU edges + b • actualV edges + c • actualW edges ≠ basis t := by
  intro h
  obtain ⟨k,hk⟩ := unit_transfers p hl hr edges he a b c t h
  exact canonical_base_no_integer_unit hl hr hb k hk

end
open Lean in
run_cmd do
  for n in [``unit_transfers,``canonical_no_actual_unit] do
    let used ← Lean.collectAxioms n
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartUnitTransfer
