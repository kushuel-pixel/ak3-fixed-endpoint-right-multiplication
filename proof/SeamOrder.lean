import SeamPull
import Mathlib.Data.List.NodupEquivFin

namespace AK3.SSeven.FreeCap.Seam
open Equiv
variable {D : Type} [DecidableEq D]

/-- In the fixed original perimeter, two adjacent live positions are
separated only by deleted slots. The distance is forward and positive,
with no wrap through the end of the original linear list. -/
theorem sublist_adjacent_interval {base : List D} (nd : base.Nodup)
    (pre tail : List D) (a b : D) (sub : (pre++a::b::tail).Sublist base) :
    ∃ n : Nat, 0<n ∧ (base.formPerm^n) a=b ∧
      ∀ j, 0<j → j<n → (base.formPerm^j) a ∉ pre++a::b::tail := by
  let L := pre++a::b::tail
  obtain ⟨f,hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp sub
  change ∀ i : Fin L.length, L.get i=base.get (f i) at hf
  let i : Fin L.length := ⟨pre.length,by simp [L]⟩
  let k : Fin L.length := ⟨pre.length+1,by simp [L]⟩
  have first : base[(f i).val]=a := by
    have h := (hf i).symm
    change base[(f i).val] = L[i.val] at h
    refine h.trans ?_
    change (pre++a::b::tail)[pre.length]=a
    simp
  have last : base[(f k).val]=b := by
    have h := (hf k).symm
    change base[(f k).val] = L[k.val] at h
    refine h.trans ?_
    change (pre++a::b::tail)[pre.length+1]=b
    rw [List.getElem_append_right (by omega)]
    have e : pre.length+1-pre.length=1 := by omega
    simp [e]
  have ik : (f i).val < (f k).val := f.strictMono (by change pre.length<pre.length+1; omega)
  let n := (f k).val-(f i).val
  have np : 0<n := by dsimp [n]; omega
  have calcP (j : Nat) (hj : j≤n) :
      (base.formPerm^j) a=base[(f i).val+j]'(by have := (f k).isLt; dsimp [n] at hj; omega) := by
    refine (congrArg (fun v : D => (base.formPerm^j) v) first.symm).trans ?_
    rw [List.formPerm_pow_apply_getElem _ nd _ _ (f i).isLt]
    congr 1
    apply Nat.mod_eq_of_lt
    have := (f k).isLt
    dsimp [n] at hj
    omega
  refine ⟨n,np,?_,?_⟩
  · have eq : (f i).val+n=(f k).val := by dsimp [n]; omega
    simpa only [eq,last] using calcP n le_rfl
  · intro j jp jn belongs
    have mem : base[(f i).val+j]'(by have := (f k).isLt; dsimp [n] at jn; omega) ∈ L :=
      (calcP j (by omega)) ▸ belongs
    obtain ⟨m,hm,e⟩ := List.mem_iff_getElem.mp mem
    have same : (f ⟨m,hm⟩).val=(f i).val+j := by
      apply nd.eq_of_getElem_eq (f ⟨m,hm⟩).isLt
      have q := (hf ⟨m,hm⟩).symm
      change base[(f ⟨m,hm⟩).val]=L[m] at q
      exact q.trans e
    have x : i < (⟨m,hm⟩ : Fin L.length) :=
      f.lt_iff_lt.mp (show (f i) < f ⟨m,hm⟩ by change (f i).val < _; omega)
    have y : (⟨m,hm⟩ : Fin L.length) < k :=
      f.lt_iff_lt.mp (show f ⟨m,hm⟩ < f k by change (f ⟨m,hm⟩).val < _; dsimp [n] at jn; omega)
    change pre.length < m at x
    change m < pre.length+1 at y
    omega

#print axioms sublist_adjacent_interval
end AK3.SSeven.FreeCap.Seam
