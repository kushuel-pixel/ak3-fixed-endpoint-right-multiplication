import CapCycleSplit

namespace AK3.SSeven.FreeCap.CapSchedule
open Equiv Switch
variable {D : Type} [DecidableEq D]

def alive : List (D×Bool) → List D := List.filterMap (fun z => if z.2 then some z.1 else none)
def ports : List (D×Bool) → List D := List.map Prod.fst

omit [DecidableEq D] in
theorem alive_append (a b : List (D×Bool)) : alive (a++b)=alive a++alive b := by
  simp [alive]

omit [DecidableEq D] in
theorem split_alive {l : List (D×Bool)} {pre tail : List D} {a : D}
    (h : alive l = pre ++ a::tail) :
    ∃ u v, l=u++(a,true)::v ∧ alive u=pre ∧ alive v=tail := by
  induction l generalizing pre with
  | nil => simp [alive] at h
  | cons p l ih =>
    obtain ⟨b,k⟩ := p
    cases k
    · change alive l = pre ++ a::tail at h
      obtain ⟨u,v,e,g,f⟩ := ih h
      exact ⟨(b,false)::u,v,by rw [e]; rfl,g,f⟩
    · change b::alive l=pre++a::tail at h
      cases pre with
      | nil =>
        obtain ⟨rfl,eq⟩ := List.cons.inj h
        exact ⟨[],l,rfl,rfl,eq⟩
      | cons p pre =>
        obtain ⟨rfl,eq⟩ := List.cons.inj h
        obtain ⟨u,v,e,g,f⟩ := ih eq
        refine ⟨(b,true)::u,v,by rw [e]; rfl,?_,f⟩
        change b::alive u=b::pre
        rw [g]

theorem form_same {l : List D} (h : l.Nodup) {a b : D}
    (ha : a∈l) (hb : b∈l) : l.formPerm.SameCycle a b := by
  cases l with
  | nil => simp at ha
  | cons x l =>
    have reach (z : D) (hz : z∈x::l) : (x::l).formPerm.SameCycle x z := by
      obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hz
      refine ⟨j,?_⟩
      rw [zpow_natCast,List.formPerm_pow_apply_head _ _ h]
      congr 1
      exact Nat.mod_eq_of_lt hj
    exact (reach a ha).symm.trans (reach b hb)

structure Layout (D : Type) [DecidableEq D] where
  boundary : List (D×Bool)
  closed : Equiv.Perm D
  distinct : (ports boundary).Nodup
  closedFixed : ∀ d ∈ ports boundary, closed d=d

def Layout.current (s : Layout D) : Equiv.Perm D :=
  s.closed * (ports s.boundary).formPerm

theorem Layout.power_mem (s : Layout D) (a : D) (ha : a∈ports s.boundary) (n : Nat) :
    ((ports s.boundary).formPerm^n) a ∈ ports s.boundary := by
  induction n with
  | zero => exact ha
  | succ n ih => rw [pow_succ',Equiv.Perm.mul_apply]; exact List.formPerm_apply_mem_of_mem ih

theorem Layout.power_natural (s : Layout D) (a : D) (ha : a∈ports s.boundary) (n : Nat) :
    (s.current^n) a = ((ports s.boundary).formPerm^n) a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',pow_succ',Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,ih]
    exact s.closedFixed _ (by
      rw [← Equiv.Perm.mul_apply,←pow_succ']
      exact s.power_mem a ha (n+1))

theorem Layout.one_face [Finite D] (s : Layout D) {a b : D}
    (ha : a∈ports s.boundary) (hb : b∈ports s.boundary) :
    s.current.SameCycle a b := by
  obtain ⟨n,_,hn⟩ := Equiv.Perm.SameCycle.exists_pow_eq' (form_same s.distinct ha hb)
  exact ⟨n,by rw [zpow_natCast,s.power_natural a ha,hn]⟩

#print axioms split_alive
#print axioms Layout.one_face
end AK3.SSeven.FreeCap.CapSchedule
