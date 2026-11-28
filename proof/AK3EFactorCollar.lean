import AK3EFactorCore

namespace AK3.EFactor
open Verify.AtomicSemantics (Word)
open FreeGroup (invRev)

theorem starts_reverse {F G : Word→Int} {m n : Nat} {v w : Word}
    (h : ∀ i<n, F ((v.drop i).take m)=G ((w.drop (n-1-i)).take m)) :
    starts F m n v=starts G m n w := by
  induction n generalizing v with
  | zero => rfl
  | succ k ih =>
    have E := h 0 (by omega)
    simp only [List.drop_zero,Nat.succ_sub_one,Nat.sub_zero] at E
    have K : ∀ i<k, F ((v.tail.drop i).take m)=G ((w.drop (k-1-i)).take m) := by
      intro i hi
      have q := h (i+1) (by omega)
      rw [show k+1-1-(i+1)=k-1-i by omega] at q
      cases v <;> simpa using q
    have T := ih K
    calc
      starts F m (k+1) v=F (v.take m)+starts F m k v.tail := rfl
      _=starts G m k w+starts G m 1 (w.drop k) := by
        rw [E,T]
        simp only [starts,Int.add_zero]
        omega
      _=starts G m (k+1) w := (starts_add G m k 1 w).symm

theorem starts_neg (F : Word→Int) (m n : Nat) (w : Word) :
    starts (fun v=>-F v) m n w= -starts F m n w := by
  induction n generalizing w with
  | zero => simp [starts]
  | succ n ih => simp only [starts,ih]; omega

theorem cut_inverse {v : Word} {m i : Nat} (H : i+m≤v.length) :
    ((invRev v).drop i).take m=invRev ((v.drop (v.length-m-i)).take m) := by
  rw [FreeGroup.invRev,List.drop_reverse,List.length_map,List.take_reverse,List.length_take,List.length_map,
    Nat.min_eq_left (by omega : v.length-i≤v.length),List.drop_take]
  have A : v.length-i-m=v.length-m-i := by omega
  have B : v.length-i-(v.length-i-m)=m := by omega
  rw [B,A]
  simp only [FreeGroup.invRev,List.map_take,List.map_drop]

theorem internal_inverse {F : Word→Int} (antisym : ∀ w, F (invRev w)= -F w) (k : Nat) (v : Word) :
    internal F k (invRev v)= -internal F k v := by
  unfold internal
  rw [FreeGroup.invRev_length,←starts_neg]
  apply starts_reverse
  intro i hi
  rw [cut_inverse (by omega : i+(k+1)≤v.length),antisym]
  rw [show v.length-(k+1)-i=v.length-k-1-i by omega]

theorem take_inverse (v : Word) (k : Nat) :
    (invRev v).take k=invRev (suffix k v) := by
  simp only [FreeGroup.invRev,List.take_reverse,List.length_map,List.map_drop,suffix]

theorem suffix_inverse (v : Word) (k : Nat) (h : k≤v.length) :
    suffix k (invRev v)=invRev (v.take k) := by
  simp only [suffix,FreeGroup.invRev,List.drop_reverse,List.length_reverse,List.length_map,List.map_take]
  rw [show v.length-(v.length-k)=k by omega]

/-- The exact cyclic signed factor score is determined by the two
length-k collars. The interior bridge terms cancel, without any
assumption of reducedness or of non-overlapping collars. -/
theorem collar {F : Word→Int} (antisym : ∀ w, F (invRev w)= -F w)
    {k : Nat} {P Q z z' : Word} (p : k≤P.length) (q : k≤Q.length)
    (l : k≤z.length) (r : k≤z'.length)
    (L : z.take k=z'.take k) (R : suffix k z=suffix k z') :
    cyclic F k (P++z++Q++invRev z)=cyclic F k (P++z'++Q++invRev z') := by
  rw [cyclic_four p l q (by simpa only [FreeGroup.invRev_length] using l),
    cyclic_four p r q (by simpa only [FreeGroup.invRev_length] using r),
    internal_inverse antisym,internal_inverse antisym]
  have C1 : seam F k P z=seam F k P z' := by simp only [seam,L]
  have C2 : seam F k z Q=seam F k z' Q := by simp only [seam,R]
  have C3 : seam F k Q (invRev z)=seam F k Q (invRev z') := by simp only [seam,take_inverse,R]
  have C4 : seam F k (invRev z) P=seam F k (invRev z') P := by
    simp only [seam,suffix_inverse z k l,suffix_inverse z' k r,L]
  rw [C1,C2,C3,C4]
  omega

theorem signed_collar (h : Word) {k : Nat} {P Q z z' : Word}
    (p : k≤P.length) (q : k≤Q.length) (l : k≤z.length) (r : k≤z'.length)
    (L : z.take k=z'.take k) (R : suffix k z=suffix k z') :
    cyclic (coordinate h) k (P++z++Q++invRev z)=cyclic (coordinate h) k (P++z'++Q++invRev z') :=
  collar (coordinate_inverse h) p q l r L R

open Lean in
run_cmd do
  for d in [``starts_reverse,``cut_inverse,``internal_inverse,``collar,``signed_collar] do
    unless (← Lean.collectAxioms d).all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {d}"
end AK3.EFactor
