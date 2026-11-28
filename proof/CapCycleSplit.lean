import BandEuler
import Mathlib.GroupTheory.Perm.List

namespace AK3.SSeven.FreeCap.CapSchedule
open Equiv Switch
variable {D : Type} [DecidableEq D]

theorem pivot (xs : List D) (a : D) (ys : List D) :
    (xs ++ a::ys).formPerm = (xs ++ [a]).formPerm * (a::ys).formPerm := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y xs =>
      simpa only [List.cons_append,List.formPerm_cons_cons,mul_assoc] using
        congrArg (fun f : Perm D => Equiv.swap x y * f) ih

theorem split_at_last (xs ys : List D) (a b : D)
    (h : (xs ++ [a] ++ ys ++ [b]).Nodup) :
    twist (xs ++ [a] ++ ys ++ [b]).formPerm a b =
      (xs ++ [a]).formPerm * (ys ++ [b]).formPerm := by
  have hh : (a :: (ys ++ [b])).Nodup := by
    have e : (xs ++ (a::(ys ++ [b]))).Nodup := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using h
    exact (List.nodup_append.mp e).2.1
  have rot := List.formPerm_eq_of_isRotated hh (List.isRotated_append (l:=[a]) (l':=ys++[b]))
  have e : (a::(ys++[b])).formPerm = (ys++[b]).formPerm * Equiv.swap a b := by
    rw [rot]
    simpa [List.append_assoc,Equiv.swap_comm] using List.formPerm_append_pair ys b a
  unfold twist
  have form : (xs ++ [a] ++ ys ++ [b]).formPerm =
      (xs ++ [a]).formPerm * (a::(ys++[b])).formPerm := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using pivot xs a (ys++[b])
  rw [form,e]
  simp [mul_assoc]

theorem split_perimeter (pre mid tail : List D) (a b : D)
    (h : (pre ++ a::mid ++ b::tail).Nodup) :
    twist (pre ++ a::mid ++ b::tail).formPerm a b =
      (mid ++ [b]).formPerm * (pre ++ a::tail).formPerm := by
  let u := pre ++ [a]
  let v := mid ++ [b] ++ tail
  have nd : (u++v).Nodup := by
    simpa only [u,v,List.append_assoc,List.cons_append,List.nil_append] using h
  have rotated := List.formPerm_eq_of_isRotated nd (List.isRotated_append (l:=u) (l':=v))
  have nd' : (mid ++ [b] ++ (tail++pre) ++ [a]).Nodup := by
    have h' := (List.perm_append_comm (l₁:=u) (l₂:=v)).nodup_iff.mp nd
    simpa only [u,v,List.append_assoc] using h'
  have e := split_at_last mid (tail++pre) b a nd'
  have endnd : ((pre++[a])++tail).Nodup := by
    have hn := List.nodup_append.mp nd
    have tailnd := (List.nodup_append.mp
      (show ((mid++[b])++tail).Nodup from hn.2.1)).2.1
    exact List.nodup_append.mpr ⟨hn.1,tailnd,fun x hx y hy =>
      hn.2.2 x hx y (List.mem_append_right _ hy)⟩
  have er := List.formPerm_eq_of_isRotated endnd
    (List.isRotated_append (l:=pre++[a]) (l':=tail))
  simpa only [u,v,twist,List.append_assoc,List.cons_append,List.nil_append,Equiv.swap_comm a b]
    using (calc
      (u++v).formPerm * Equiv.swap b a
          = (v++u).formPerm * Equiv.swap b a := by rw [rotated]
      _ = _ := by
        have e' : (v++u).formPerm * Equiv.swap b a =
            (mid++[b]).formPerm * ((tail++pre)++[a]).formPerm := by
          simpa only [u,v,List.append_assoc,twist] using e
        rw [e']
        congr 1
        simpa only [List.append_assoc,List.cons_append,List.nil_append] using er.symm)

#print axioms split_at_last
#print axioms split_perimeter
end AK3.SSeven.FreeCap.CapSchedule
