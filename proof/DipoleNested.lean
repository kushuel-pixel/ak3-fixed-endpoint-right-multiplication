import DipoleContract

namespace AK3.SSeven.FreeCap.Dipole
open Equiv Switch SewnCount BandDeletion BandOverlay Seam CapSchedule ScaffoldBands
variable {D : Type} [Finite D] [DecidableEq D]

def nested : List (List D×List D) → List D
  | [] => []
  | (left,right)::xs => left ++ nested xs ++ right

def pairedRotation (boxes : List (List D×List D)) : Perm D :=
  (boxes.map fun B => (B.2++B.1).formPerm).prod

inductive SplitTrace : Perm D → Perm D → Prop
  | refl (p) : SplitTrace p p
  | step {p q} (a b : D) : a≠b → p.SameCycle a b →
    SplitTrace (twist p a b) q → SplitTrace p q

theorem trace_zero {p q : Perm D} (trace : SplitTrace p q)
    (es : List (D×D)) (nd : (used es).Nodup) (z : gap p es=0) :
    gap q es=0 := by
  induction trace with
  | refl => exact z
  | step a b hn hs _ ih => exact ih (split_zero _ es a b hn hs nd z)

theorem ext_same_cycle (ext : Perm D) (l : List D) (nd : l.Nodup)
    (fix : ∀ d∈l, ext d=d) (a b : D) (ha : a∈l) (hb : b∈l) :
    (ext*l.formPerm).SameCycle a b := by
  obtain ⟨n,_,e⟩ := (form_same nd ha hb).exists_pow_eq'
  have aux (k : Nat) : ((ext*l.formPerm)^k) a=(l.formPerm^k) a ∧ (l.formPerm^k) a∈l := by
    induction k with
    | zero => simpa using ha
    | succ k ih =>
      have hm := List.formPerm_apply_mem_of_mem ih.2
      simp only [pow_succ',Perm.mul_apply,ih.1]
      exact ⟨fix _ hm,hm⟩
  exact ⟨n,by rw [zpow_natCast,(aux n).1,e]⟩

theorem split_lists (ext : Perm D) (l r : List D) (nonL : l≠[]) (nonR : r≠[])
    (nd : (l++r).Nodup) (fix : ∀ d∈l++r, ext d=d) :
    ∃ a b, a≠b ∧ (ext*(l++r).formPerm).SameCycle a b ∧
      twist (ext*(l++r).formPerm) a b = ext*l.formPerm*r.formPerm := by
  let a := l.getLast nonL
  let b := r.getLast nonR
  have ha := List.getLast_mem nonL
  have hb := List.getLast_mem nonR
  have ne := (List.nodup_append.mp nd).2.2 a ha b hb
  have l' : l.dropLast++[a]=l := List.dropLast_append_getLast nonL
  have r' : r.dropLast++[b]=r := List.dropLast_append_getLast nonR
  have lr : l.dropLast++[a]++r.dropLast++[b]=l++r := by
    rw [List.append_assoc _ r.dropLast [b],l',r']
  have nd' : (l.dropLast++[a]++r.dropLast++[b]).Nodup := lr.symm ▸ nd
  have x := split_at_last l.dropLast r.dropLast a b nd'
  rw [lr,l',r'] at x
  refine ⟨a,b,ne,ext_same_cycle ext (l++r) nd fix a b
    (List.mem_append_left _ ha) (List.mem_append_right _ hb),?_⟩
  change (ext*(l++r).formPerm)*swap a b=_
  rw [mul_assoc,←show twist (l++r).formPerm a b=(l++r).formPerm*swap a b from rfl,x,mul_assoc]

/-- Splitting the merged circle into nested paired packets uses
only cuts inside a single current vertex. Packet interiors need
not be singleton: the two unpaired common-edge slots can stay in
the endpoint packets until pruning. -/
theorem nested_trace (boxes : List (List D×List D)) :
    ∀ (ext : Perm D), (nested boxes).Nodup →
      (∀ d∈nested boxes, ext d=d) →
      (∀ B∈boxes, B.1≠[] ∧ B.2≠[]) →
      SplitTrace (ext*(nested boxes).formPerm) (ext*pairedRotation boxes) := by
  induction boxes with
  | nil => intro ext _ _ _; exact .refl _
  | cons B boxes ih =>
    intro ext nd fix non
    obtain ⟨l,r⟩ := B
    have ndR : ((r++l)++nested boxes).Nodup := by
      apply (List.perm_append_comm (l₁ := l++nested boxes) (l₂ := r)).nodup_iff.mp at nd
      simpa [nested,List.append_assoc] using nd
    have fixed' : ∀ d∈(r++l)++nested boxes, ext d=d := by
      intro d m
      apply fix
      simpa [nested,List.mem_append,or_assoc,or_left_comm,or_comm] using m
    have orig : (nested ((l,r)::boxes)).formPerm = ((r++l)++nested boxes).formPerm := by
      have nd0 : ((l++nested boxes)++r).Nodup := by simpa [nested,List.append_assoc] using nd
      simpa only [nested,List.append_assoc] using
        List.formPerm_eq_of_isRotated nd0 (List.isRotated_append (l := l++nested boxes) (l' := r))
    have common : ext*pairedRotation ((l,r)::boxes) =
        (ext*(r++l).formPerm)*pairedRotation boxes := by simp [pairedRotation,mul_assoc]
    have keep (d : D) (mem : d∈nested boxes) : (ext*(r++l).formPerm) d=d := by
      have sep := (List.nodup_append.mp ndR).2.2
      rw [Perm.mul_apply,List.formPerm_apply_of_notMem (fun m => sep d m d mem rfl)]
      exact fixed' d (List.mem_append_right _ mem)
    have next := ih (ext*(r++l).formPerm) (List.nodup_append.mp ndR).2.1 keep
      (fun z m => non z (List.mem_cons_of_mem _ m))
    rw [common]
    by_cases empty : nested boxes=[]
    · rw [orig,empty,List.append_nil]
      simpa only [empty,List.formPerm_nil,mul_one] using next
    · have non0 := (non (l,r) List.mem_cons_self).2
      have nonL : r++l≠[] := by simp [non0]
      obtain ⟨a,b,ne,same,step⟩ := split_lists ext (r++l) (nested boxes) nonL empty ndR fixed'
      rw [orig]
      exact .step a b ne same (step.symm ▸ next)

#print axioms nested_trace
#print axioms trace_zero
end AK3.SSeven.FreeCap.Dipole
