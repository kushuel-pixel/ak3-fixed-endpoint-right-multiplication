import AK3EAxisPetalDegree

namespace AK3.EFactor
open Verify.AtomicSemantics (Letter Word)
open FreeGroup (invRev)

def starts (F : Word→Int) (m : Nat) : Nat→Word→Int
  | 0,_ => 0
  | n+1,w => F (w.take m)+starts F m n w.tail

theorem starts_add (F : Word→Int) (m a b : Nat) (w : Word) :
    starts F m (a+b) w=starts F m a w+starts F m b (w.drop a) := by
  induction a generalizing w with
  | zero => simp [starts]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [starts,ih,Int.add_assoc]
    cases w <;> simp

theorem starts_congr {F G : Word→Int} {m n : Nat} {v w : Word}
    (h : ∀ i<n, F ((v.drop i).take m)=G ((w.drop i).take m)) :
    starts F m n v=starts G m n w := by
  induction n generalizing v w with
  | zero => rfl
  | succ n ih =>
    have H := h 0 (by omega)
    simp only [List.drop_zero] at H
    simp only [starts,H]
    congr 1
    apply ih
    intro i hi
    have z := h (i+1) (by omega)
    cases v <;> cases w <;> simpa using z

def suffix (k : Nat) (v : Word) : Word := v.drop (v.length-k)
def internal (F : Word→Int) (k : Nat) (v : Word) : Int :=
  starts F (k+1) (v.length-k) v
def seam (F : Word→Int) (k : Nat) (v w : Word) : Int :=
  starts F (k+1) k (suffix k v++w.take k)
def cyclic (F : Word→Int) (k : Nat) (v : Word) : Int :=
  starts F (k+1) v.length (v++v.take k)

theorem suffix_length {k : Nat} {s : Word} (h : k≤s.length) :
    (suffix k s).length=k := by unfold suffix; rw [List.length_drop]; omega

theorem internal_open (F : Word→Int) (k : Nat) (s tail : Word) :
    starts F (k+1) (s.length-k) (s++tail)=internal F k s := by
  unfold internal
  apply starts_congr
  intro i hi
  rw [List.drop_append_of_le_length (by omega : i≤s.length)]
  rw [List.take_append_of_le_length (by rw [List.length_drop]; omega)]

theorem seam_open {k : Nat} {s : Word} (F : Word→Int) (h : k≤s.length) (tail : Word) :
    starts F (k+1) k (suffix k s++tail)=seam F k s tail := by
  unfold seam
  apply starts_congr
  intro i hi
  have hi' : i≤(suffix k s).length := by rw [suffix_length h]; omega
  rw [List.drop_append_of_le_length hi',List.drop_append_of_le_length hi']
  rw [List.take_append,List.take_append,List.take_take]
  have L : (suffix k s |>.drop i).length=k-i := by rw [List.length_drop,suffix_length h]
  rw [Nat.min_eq_left (by rw [L]; omega)]

theorem block_split {k : Nat} {s : Word} (F : Word→Int) (h : k≤s.length) (t : Word) :
    starts F (k+1) s.length (s++t)=internal F k s+seam F k s t := by
  nth_rw 1 [show s.length=(s.length-k)+k by omega]
  rw [starts_add,internal_open,List.drop_append_of_le_length (Nat.sub_le _ _)]
  exact congrArg (_+·) (seam_open F h t)

theorem cyclic_four {F : Word→Int} {k : Nat} {a b c d : Word}
    (A : k≤a.length) (B : k≤b.length) (C : k≤c.length) (D : k≤d.length) :
    cyclic F k (a++b++c++d)=
      internal F k a+internal F k b+internal F k c+internal F k d+
      (seam F k a b+seam F k b c+seam F k c d+seam F k d a) := by
  let tail := (a++b++c++d).take k
  have t : tail=a.take k := by unfold tail; simp only [List.append_assoc]; rw [List.take_append_of_le_length A]
  unfold cyclic
  change starts F (k+1) (a++b++c++d).length ((a++b++c++d)++tail)=_
  simp only [List.length_append,List.append_assoc]
  rw [starts_add, List.drop_append_length,starts_add,List.drop_append_length,starts_add,List.drop_append_length]
  rw [block_split F A,block_split F B,block_split F C,block_split F D]
  unfold seam
  rw [List.take_append_of_le_length B,List.take_append_of_le_length C,List.take_append_of_le_length D,
    t,List.take_take,Nat.min_self]
  omega

/-- Signed occurrence of one oriented factor, minus its inverse. This
works for either representative and gives zero for a self-inverse factor. -/
def coordinate (h w : Word) : Int :=
  (if w=h then 1 else 0)-(if w=invRev h then 1 else 0)

theorem coordinate_inverse (h w : Word) : coordinate h (invRev w) = -coordinate h w := by
  have e : invRev w=h ↔ w=invRev h := by
    constructor
    · intro h; simpa only [FreeGroup.invRev_invRev] using congrArg invRev h
    · intro h; simpa only [FreeGroup.invRev_invRev] using congrArg invRev h
  have f : invRev w=invRev h ↔ w=h := by
    constructor
    · intro h; simpa only [FreeGroup.invRev_invRev] using congrArg invRev h
    · exact congrArg invRev
  simp only [coordinate,e,f]
  omega

open Lean in
run_cmd do
  for d in [``starts_congr,``internal_open,``seam_open,``block_split,``cyclic_four,``coordinate_inverse] do
    unless (← Lean.collectAxioms d).all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {d}"
end AK3.EFactor
