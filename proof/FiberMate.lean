import FiberBands

namespace AK3.SSeven.FreeCap.ComponentCensus
open Equiv BandDeletion BandOverlay CapSchedule SewnCount ScaffoldBands Switch
variable {D : Type}

theorem used_len (tr : List (D×D)) : (used tr).length=2*tr.length := by
  induction tr with
  | nil => rfl
  | cons a tr ih =>
    change (used tr).length+2=2*(tr.length+1)
    omega

theorem used_slot (tr : List (D×D)) (j : Fin tr.length) (b : Bool) :
    (used tr)[2*j.val+b.toNat]? = some (if b then tr[j.val].2 else tr[j.val].1) := by
  induction tr with
  | nil => exact Fin.elim0 j
  | cons a tr ih =>
    obtain ⟨n,hn⟩ := j
    cases n with
    | zero => cases b <;> rfl
    | succ n =>
      have h : n<tr.length := by simp only [List.length_cons] at hn; omega
      have e : 2*(n+1)+b.toNat = (2*n+b.toNat)+2 := by omega
      change (a.1::a.2::used tr)[2*(n+1)+b.toNat]? = _
      rw [e]
      exact ih ⟨n,h⟩

theorem slots_distinct {tr : List (D×D)} (nd : (used tr).Nodup)
    {i j : Fin tr.length} {a b : Bool}
    (e : (if a then tr[i.val].2 else tr[i.val].1) =
      (if b then tr[j.val].2 else tr[j.val].1)) : i=j ∧ a=b := by
  have lt : 2*i.val+a.toNat < (used tr).length := by
    rw [used_len]
    have h := i.isLt
    cases a
    · simp
    · change 2*i.val+1 < 2*tr.length
      omega
  have ep := (used_slot tr i a).trans ((congrArg some e).trans (used_slot tr j b).symm)
  have ij := nd.eq_of_getElem?_eq lt ep
  have vi : i.val=j.val := by cases a <;> cases b <;> simp at ij <;> omega
  refine ⟨Fin.ext vi,?_⟩
  cases a <;> cases b <;> simp_all

theorem local_used_nodup (p : Perm D) (tr : List (D×D)) (k : Components p tr)
    (nd : (used tr).Nodup) : (used (localPairs p tr k)).Nodup := by
  classical
  unfold localPairs used
  rw [List.nodup_iff_pairwise_ne,List.pairwise_flatMap]
  constructor
  · intro e he
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp he
    have ne : (localEdge p tr k j).1 ≠ (localEdge p tr k j).2 := by
      intro h
      have s := slots_distinct nd (i:=j.val) (j:=j.val) (a:=false) (b:=true)
        (congrArg (fun x : CellPorts p tr k => x.val) h)
      cases s.2
    simp [List.pairwise_cons,ne]
  · rw [List.pairwise_map]
    apply (List.nodup_iff_pairwise_ne.mp (Finset.nodup_toList _)).imp
    intro i j ne x hx y hy ex
    have f (j : CellEdges p tr k) {x : CellPorts p tr k}
        (m : x∈[(localEdge p tr k j).1,(localEdge p tr k j).2]) :
        ∃ b : Bool, x.val = if b then tr[j.val.val].2 else tr[j.val.val].1 := by
      have m : x=(localEdge p tr k j).1 ∨ x=(localEdge p tr k j).2 := by simpa using m
      rcases m with h|h
      · exact ⟨false,congrArg Subtype.val h⟩
      · exact ⟨true,congrArg Subtype.val h⟩
    obtain ⟨a,ha⟩ := f i hx
    obtain ⟨b,hb⟩ := f j hy
    have e := ha.symm.trans ((congrArg (fun x : CellPorts p tr k => x.val) ex).trans hb)
    exact ne (Subtype.ext (slots_distinct nd e).1)

variable [Finite D] [DecidableEq D]

omit [Finite D] in
theorem edges_stay (p : Perm D) (tr : List (D×D)) (x : D) :
    cls p tr (bandPerm tr x)=cls p tr x :=
  cls_product p tr tr (fun _ h => h) x

def localMate (p : Perm D) (tr : List (D×D)) (k : Components p tr) :
    Perm (CellPorts p tr k) :=
  fiberPerm (bandPerm tr) (cls p tr) (edges_stay p tr) k

omit [Finite D] in
theorem bands_restrict (p : Perm D) (tr : List (D×D)) (k : Components p tr)
    (nd : (used tr).Nodup) :
    bandPerm (localPairs p tr k) = localMate p tr k := by
  apply pointwise_band (local_used_nodup p tr k nd)
  · rintro ⟨a,b⟩ h
    obtain ⟨u,v⟩ := partners tr nd a.val b.val ((local_mem_iff p tr k a b).mp h)
    exact ⟨Subtype.ext u,Subtype.ext v⟩
  · intro x hx
    apply Subtype.ext
    apply unused_band
    intro h
    obtain ⟨⟨a,b⟩,m,e|e⟩ := used_mem.mp h
    · have e' : x.val=a := e
      have xa : cls p tr a=k := (congrArg (cls p tr) e').symm.trans x.property
      have kb : cls p tr b=k := (cls_band p tr m).symm.trans xa
      have m' : (x.val,b)∈tr := by rwa [e']
      exact hx (used_mem.mpr ⟨(x,⟨b,kb⟩),(local_mem_iff p tr k _ _).mpr m',.inl rfl⟩)
    · have e' : x.val=b := e
      have xb : cls p tr b=k := (congrArg (cls p tr) e').symm.trans x.property
      have ka : cls p tr a=k := (cls_band p tr m).trans xb
      have m' : (a,x.val)∈tr := by rwa [e']
      exact hx (used_mem.mpr ⟨(⟨a,ka⟩,x),(local_mem_iff p tr k _ _).mpr m',.inr rfl⟩)

theorem faces_restrict (p : Perm D) (tr : List (D×D)) (k : Components p tr)
    (nd : (used tr).Nodup) :
    faces (localV p tr k) (localPairs p tr k)=localF p tr k := by
  unfold faces
  rw [bands_restrict p tr k nd]
  apply Equiv.ext
  intro x
  apply Subtype.ext
  rfl

theorem piece_nonnegative (p : Perm D) (tr : List (D×D))
    (nd : (used tr).Nodup) (k : Components p tr) : 0≤pieceGap p tr k := by
  have e := gap_nonnegative (localV p tr k) (localPairs p tr k)
    (proper_of_used (local_used_nodup p tr k nd))
  unfold gap deficit at e
  rw [local_comp_one,local_e_count,faces_restrict p tr k nd,local_v_count,local_f_count] at e
  simpa [pieceGap] using e

theorem all_pieces_zero (p : Perm D) (tr : List (D×D))
    (nd : (used tr).Nodup) (h : gap p tr=0) : ∀ k, pieceGap p tr k=0 := by
  classical
  let := Fintype.ofFinite (Components p tr)
  exact piece_gap_zero p tr h (piece_nonnegative p tr nd)

#print axioms local_used_nodup
#print axioms bands_restrict
#print axioms all_pieces_zero
end AK3.SSeven.FreeCap.ComponentCensus
