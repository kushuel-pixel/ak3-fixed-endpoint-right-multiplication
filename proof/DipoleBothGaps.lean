import DipoleMirror

namespace AK3.SSeven.FreeCap.Dipole
open Equiv Switch SewnCount BandDeletion BandOverlay Seam CapSchedule ScaffoldBands
variable {D : Type} [Finite D] [DecidableEq D]

/-- If the only active sides of a packet are x and y, either cyclic
direction between them gives an exact uninterrupted gap. This covers
the two common-band dummy slots independently of where the packet
is cut into a linear list. -/
theorem cyclic_packet_interval (ext : Perm D) (boxes : List (List D×List D))
    (nd : (nested boxes).Nodup) (fix : ∀ d∈nested boxes, ext d=d)
    (B : List D×List D) (m : B∈boxes) (es : List (D×D)) (a b : D)
    (ha : a∈packet B) (hb : b∈packet B) (ne : a≠b)
    (only : ∀ d∈packet B, d∈used es → d=a ∨ d=b) :
    AliveInterval (ext*pairedRotation boxes) es a b := by
  classical
  let p := ext*pairedRotation boxes
  have pw (n : Nat) : (p^n) a=((packet B).formPerm^n) a :=
    packet_power ext boxes nd fix B m a ha n
  have ro : ((packet B).formPerm).SameCycle a b := form_same (box_nd nd B m) ha hb
  obtain ⟨k,_,ks⟩ := ro.exists_pow_eq'
  have ex : ∃ n : Nat, (p^n) a=b := ⟨k,(pw k).trans ks⟩
  let n := Nat.find ex
  have eq : (p^n) a=b := Nat.find_spec ex
  have pos : 0<n := by
    by_contra! none
    have zero : n=0 := by omega
    rw [zero] at eq
    exact ne eq
  refine ⟨n,pos,eq,?_⟩
  intro j jp jn usedJ
  have local_mem (k : Nat) : ((packet B).formPerm^k) a∈packet B := by
    induction k with
    | zero => simpa using ha
    | succ k ih =>
      rw [pow_succ',Perm.mul_apply]
      exact List.formPerm_apply_mem_of_mem ih
  have jIn := (pw j).symm ▸ local_mem j
  have e := only _ jIn usedJ
  rcases e with go|hit
  · have earlier : (p^(n-j)) a=b := by
      calc
        _ = (p^(n-j)) ((p^j) a) := by rw [go]
        _ = (p^n) a := by
          rw [←Perm.mul_apply,←pow_add,show n-j+j=n by omega]
        _ = _ := eq
    exact (Nat.not_le_of_lt (show n-j<n by omega)) (Nat.find_min' ex earlier)
  · exact (Nat.not_le_of_lt jn) (Nat.find_min' ex hit)

theorem both_packet_gaps (ext : Perm D) (boxes : List (List D×List D))
    (nd : (nested boxes).Nodup) (fix : ∀ d∈nested boxes, ext d=d)
    (B : List D×List D) (m : B∈boxes) (es : List (D×D)) (a b : D)
    (ha : a∈packet B) (hb : b∈packet B) (ne : a≠b)
    (only : ∀ d∈packet B, d∈used es → d=a ∨ d=b) :
    let r := ext*pairedRotation boxes
    (faces r es).SameCycle (r a) b ∧ (faces r es).SameCycle (r b) a := by
  exact ⟨interval_gap_same _ es _ _ (cyclic_packet_interval ext boxes nd fix B m es a b ha hb ne only),
    interval_gap_same _ es _ _ (cyclic_packet_interval ext boxes nd fix B m es b a hb ha (Ne.symm ne)
      (fun d dm du => (only d dm du).symm))⟩

#print axioms both_packet_gaps
end AK3.SSeven.FreeCap.Dipole
