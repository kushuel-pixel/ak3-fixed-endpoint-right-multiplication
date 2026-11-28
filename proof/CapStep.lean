import CapLayout

namespace AK3.SSeven.FreeCap.CapSchedule
open Equiv Switch
variable {D : Type} [DecidableEq D] [Finite D]

theorem Layout.remove_adjacent (s : Layout D) (pre tail : List D) (a b : D)
    (h : alive s.boundary = pre ++ a::b::tail) :
    a≠b ∧ s.current.SameCycle a b ∧
      ∃ r : Layout D, alive r.boundary = pre++tail ∧ r.current=twist s.current a b := by
  obtain ⟨u,v,uv,up,vp⟩ := split_alive h
  obtain ⟨m,w,vw,mp,wp⟩ := split_alive (pre:=[]) vp
  have sb : s.boundary=u++(a,true)::m++(b,true)::w := by rw [uv,vw]; simp [List.cons_append]
  have forward : ports s.boundary = ports u ++ a::ports m ++ b::ports w := by
    simp [sb,ports]
  have nd : (ports u ++ a::ports m ++ b::ports w).Nodup := forward ▸ s.distinct
  have ha : a ∈ ports s.boundary := by simp [forward]
  have hb : b ∈ ports s.boundary := by simp [forward]
  have ne : a ≠ b := by
    intro e
    have hN : (ports u ++ (a::(ports m ++ b::ports w))).Nodup := by
      simpa only [List.append_assoc,List.cons_append] using nd
    exact (List.nodup_cons.mp (List.nodup_append.mp hN).2.1).1
      (List.mem_append_right _ (e.symm ▸ List.mem_cons_self))
  let new := u++(a,false)::w
  let cut := ports m ++ [b]
  have new_ports : ports new = ports u ++ a::ports w := by simp [new,ports]
  have nperm : (cut ++ ports new).Perm (ports s.boundary) := by
    rw [forward,new_ports]
    have t := (List.perm_append_comm (l₁:=cut) (l₂:=ports u ++ [a])).append_right (ports w)
    simpa only [cut,List.append_assoc,List.cons_append,List.nil_append] using t
  have nd2 := List.nodup_append.mp (nperm.nodup_iff.mpr s.distinct)
  let r : Layout D :=
    { boundary := new
      closed := s.closed * cut.formPerm
      distinct := nd2.2.1
      closedFixed := by
        intro d hd
        rw [Equiv.Perm.mul_apply,List.formPerm_apply_of_notMem (fun h => nd2.2.2 d h d hd rfl)]
        exact s.closedFixed d (nperm.mem_iff.mp (List.mem_append_right _ hd)) }
  refine ⟨ne,s.one_face ha hb,r,?_,?_⟩
  · change alive new = pre++tail
    dsimp only [new]
    rw [alive_append,up]
    change pre ++ alive w = pre++tail
    rw [wp]
  · change (s.closed * cut.formPerm) * (ports new).formPerm =
        (s.closed * (ports s.boundary).formPerm) * Equiv.swap a b
    rw [mul_assoc,mul_assoc,forward,new_ports]
    exact congrArg (fun p : Equiv.Perm D => s.closed*p)
      (split_perimeter (ports u) (ports m) (ports w) a b nd).symm

#print axioms Layout.remove_adjacent
end AK3.SSeven.FreeCap.CapSchedule
