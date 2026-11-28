import AK3EThetaGraph

namespace AK3.ESymbolic.Theta
open Verify.AtomicSemantics (Letter Word)
open AK3.Terminal.SPSM.E3Graph
open AK3.ESignedLoops (Signed)

abbrev Signs := Fin 2 → Bool

def opposite (σ : Signs) : Signs := fun g => !(σ g)

theorem bool_opp {a b : Bool} : a≠b ↔ a= !b := by cases a <;> cases b <;> decide

def Labeled (σ : Signs) (w : Word) (K : Nat → Int) : Prop :=
  ∀ i (hi : i < w.length),
    (w[i].2=σ w[i].1 → K i < K (i+1)) ∧
    (w[i].2≠σ w[i].1 → K (i+1) < K i)

def level0 (σ : Signs) (w : Word) : Nat → Int
  | 0 => 0
  | i+1 => level0 σ w i + if h : i < w.length then
      if w[i].2=σ w[i].1 then 1 else -1
    else 0

theorem level0_edge {σ w i} (hi : i < List.length w) :
    level0 σ w (i+1)=level0 σ w i + (if w[i].2=σ w[i].1 then 1 else -1) := by
  simp [level0,hi]

theorem level0_bounds (σ : Signs) (w : Word) (i : Nat) :
    -(i:Int) ≤ level0 σ w i ∧ level0 σ w i ≤ i := by
  induction i with
  | zero => simp [level0]
  | succ i ih =>
    by_cases hi : i < w.length
    · rw [level0_edge hi]
      split <;> omega
    · rw [level0]
      simp only [dite_eq_right hi,add_zero]
      omega

theorem uniform_index {σ w} (S : Signed σ w) {i} (hi : i < List.length w) :
    w[i].2=σ w[i].1 := S _ (List.getElem_mem hi)

theorem uniform_neg_index {σ w} (S : Signed (opposite σ) w) {i} (hi : i < List.length w) :
    w[i].2≠σ w[i].1 := bool_opp.mpr (S _ (List.getElem_mem hi))

theorem index_uniform {σ w} (S : ∀ i (hi : i < List.length w), w[i].2=σ w[i].1) : Signed σ w := by
  intro a ha
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ha
  exact S i hi

theorem index_uniform_neg {σ w} (S : ∀ i (hi : i < List.length w), w[i].2≠σ w[i].1) :
    Signed (opposite σ) w := by
  apply index_uniform
  intro i hi
  exact bool_opp.mp (S i hi)

theorem uniform_level0 {σ w} (S : Signed σ w) (i : Nat) (hi : i≤w.length) :
    level0 σ w i=i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h : i < w.length := by omega
    rw [level0_edge h,ite_eq_left (uniform_index S h),ih (by omega)]
    omega

theorem uniform_level0_neg {σ w} (S : Signed (opposite σ) w) (i : Nat) (hi : i≤w.length) :
    level0 σ w i= -(i:Int) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h : i < w.length := by omega
    rw [level0_edge h,ite_eq_right (uniform_neg_index S h),ih (by omega)]
    omega

def corrected (σ : Signs) (w : Word) (k : Nat) (gap : Int) (i : Nat) : Int :=
  level0 σ w i + if k < i then gap else 0

theorem corrected_labels {σ w k gap}
    (control : ∀ (hi : k < List.length w),
      (w[k].2=σ w[k].1 → 0≤gap) ∧ (w[k].2≠σ w[k].1 → gap≤0)) :
    Labeled σ w (corrected σ w k gap) := by
  intro i hi
  have eq := level0_edge (σ:=σ) hi
  by_cases ik : i=k
  · subst i
    have C := control hi
    simp only [corrected,Nat.lt_irrefl,ite_false,add_zero,Nat.lt_succ_self,ite_true]
    rw [eq]
    constructor
    · intro e
      simp only [ite_eq_left e]
      have P := C.1 e
      omega
    · intro e
      simp only [ite_eq_right e]
      have P := C.2 e
      omega
  · have D : (k < i) ↔ (k < i+1) := by omega
    simp only [corrected,←D]
    rw [eq]
    constructor
    · intro e
      simp only [ite_eq_left e]
      omega
    · intro e
      simp only [ite_eq_right e]
      omega

/-- Extend a prescribed boundary height difference over a finite arm.
Pure arms impose their length interval in one direction. A mixed arm
can absorb any extra difference on one edge in the matching direction. -/
theorem arm_levels (σ : Signs) (w : Word) (target : Int)
    (up : Signed σ w → (w.length:Int)≤target)
    (down : Signed (opposite σ) w → target≤ -(w.length:Int)) :
    ∃ K : Nat→Int, K 0=0 ∧ K w.length=target ∧ Labeled σ w K := by
  let base := level0 σ w w.length
  by_cases equal : target=base
  · exact ⟨level0 σ w,rfl,equal.symm,fun i hi => by
      rw [level0_edge hi]
      constructor
      · intro e; simp [e]
      · intro e; simp [e]⟩
  have can : ∃ i, ∃ hi : i < w.length,
      (w[i].2=σ w[i].1 ∧ base≤target) ∨ (w[i].2≠σ w[i].1 ∧ target≤base) := by
    by_cases rel : base≤target
    · have ex : ∃ i, ∃ hi : i < w.length, w[i].2=σ w[i].1 := by
        by_contra h
        have S : Signed (opposite σ) w := index_uniform_neg (fun i hi H => h ⟨i,hi,H⟩)
        have t := uniform_level0_neg S w.length le_rfl
        change base= -(w.length:Int) at t
        have p := down S
        omega
      obtain ⟨i,hi,e⟩ := ex
      exact ⟨i,hi,Or.inl ⟨e,rel⟩⟩
    · have ex : ∃ i, ∃ hi : i < w.length, w[i].2≠σ w[i].1 := by
        by_contra h
        have S : Signed σ w := index_uniform (fun i hi => by
          by_contra e
          exact h ⟨i,hi,e⟩)
        have t := uniform_level0 S w.length le_rfl
        change base=(w.length:Int) at t
        have p := up S
        omega
      obtain ⟨i,hi,e⟩ := ex
      exact ⟨i,hi,Or.inr ⟨e,by omega⟩⟩
  obtain ⟨k,hk,h⟩ := can
  refine ⟨corrected σ w k (target-base),by simp [corrected,level0],?_,?_⟩
  · change base+(if k < w.length then target-base else 0)=target
    simp [hk]
  · apply corrected_labels
    intro hi
    rcases h with ⟨e,b⟩ | ⟨e,b⟩
    · exact ⟨fun _ => by omega, fun c => False.elim (c e)⟩
    · exact ⟨fun c => False.elim (e c), fun _ => by omega⟩

open Lean in
run_cmd do
  for d in [``level0_bounds,``uniform_level0,``uniform_level0_neg,``corrected_labels,``arm_levels] do
    unless (← Lean.collectAxioms d).all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {d}"
end AK3.ESymbolic.Theta
