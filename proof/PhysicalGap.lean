import LiteralMirrorSeal

namespace AK3.SSeven.FreeCap.LiteralMirror
open Equiv SewnCount Scaffold CapSchedule BandOverlay Seam

theorem clock_power_exact {ds : List Cell} (f : FaceId ds) (u : Slot f) (n : Nat) :
    ((duel ds)^n) (sideF f u) = .inr ⟨f,atSlot f (u.val+n)⟩ := by
  let p := (clock f).formPerm
  let x := sideF f u
  have m : x∈clock f := (clock_mem f x).mpr ⟨u,rfl⟩
  have aux (k : Nat) : ((duel ds)^k) x = (p^k) x ∧ (p^k) x∈clock f := by
    induction k with
    | zero => simpa using m
    | succ k ih =>
      rw [pow_succ',pow_succ',Perm.mul_apply,Perm.mul_apply,ih.1]
      obtain ⟨v,eq⟩ := (clock_mem f _).mp ih.2
      refine ⟨?_,List.formPerm_apply_mem_of_mem ih.2⟩
      rw [eq]
      exact (clock_step f v).symm
  rw [(aux n).1]
  have e := List.formPerm_pow_apply_getElem (clock f) (clock_nd f) n u.val (by simp)
  simpa [clock,atSlot,x,p] using e

/-- The literal forward tape is the actual cyclic first-return
interval on the exact physical row, not an independent circle model. -/
theorem actual_after_interval {ds : List Cell} (f : FaceId ds) (u : Slot f)
    (i : Sheet) (s : Bool) (hf : Anchored.rowWord f=faceWord i s)
    (st : Anchored.stable ⟨f,u⟩) :
    let w := Anchored.rowWord f
    let d := distanceAfter w u.val
    2≤d ∧ d≤5 ∧
    isT (exactLabel ds (((duel ds)^d) (sideF f u)))=true ∧
    (∀ k, 0<k → k<d → isT (exactLabel ds (((duel ds)^k) (sideF f u)))=false) ∧
    afterTape w u.val = (List.range (d-1)).map
      (fun k => exactLabel ds (((duel ds)^(k+1)) (sideF f u))) := by
  let w := Anchored.rowWord f
  let d := distanceAfter w u.val
  have readk (k : Nat) : exactLabel ds (((duel ds)^k) (sideF f u)) = letter w (u.val+k) := by
    rw [clock_power_exact]
    exact physical_read f _
  have hst : isT (letter (faceWord i s) u.val)=true := by
    rw [←hf]
    have eq := physical_read f u.val
    rw [physical_slot] at eq
    have st' : (Anchored.read ⟨f,u⟩).1=1 := st
    simp [←eq,isT,st']
  have hlen : u.val<(faceWord i s).length := by rw [←hf,width]; exact u.isLt
  have ok : checkAfter w u.val=true := by
    change checkAfter (Anchored.rowWord f) u.val=true
    rw [hf]
    exact (mirror_entry i s u.val hlen hst).2.1
  simp only [checkAfter,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨lo,hi⟩,last⟩,ordinary⟩ := ok
  refine ⟨lo,hi,by rw [readk]; exact last,?_,?_⟩
  · intro k kp kl
    rw [readk]
    have kl' : k<d := kl
    change 2≤d at lo
    have h0 := List.all_eq_true.mp ordinary (k-1) (List.mem_range.mpr (by change k-1<d-1; omega))
    have eq : u.val+1+(k-1)=u.val+k := by omega
    rw [eq] at h0
    simpa using h0
  · unfold afterTape
    apply List.map_congr_left
    intro k _
    rw [readk]
    congr 1
    omega

#print axioms actual_after_interval
end AK3.SSeven.FreeCap.LiteralMirror
