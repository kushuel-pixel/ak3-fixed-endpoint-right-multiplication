import DipoleSuppress

namespace AK3.SSeven.FreeCap.Dipole
open Equiv Switch SewnCount BandDeletion BandOverlay Seam CapSchedule ScaffoldBands
variable {D : Type} [Finite D] [DecidableEq D]

omit [Finite D] in
theorem interval_gap_same (p : Perm D) (es : List (D×D)) (a b : D)
    (h : AliveInterval p es a b) :
    (faces p es).SameCycle (p a) b := by
  obtain ⟨n,np,eq,unused⟩ := h
  have tr (k : Nat) (le : k<n) : ((faces p es)^k) (p a)=(p^(k+1)) a := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',Perm.mul_apply,ih (by omega)]
      change p (bandPerm es ((p^(k+1)) a)) = (p^(k+1+1)) a
      rw [unused_band _ _ (unused (k+1) (by omega) (by omega))]
      exact congrArg (fun v : Perm D => v a) (pow_succ' p (k+1)).symm
  refine ⟨(n-1 : Nat),?_⟩
  rw [zpow_natCast,tr _ (by omega),show n-1+1=n by omega,eq]

omit [Finite D] in
theorem pull_mate {p : Perm D} {es tail : List (D×D)} {a b : D}
    (h : Pull p es a b tail) (nd : (used es).Nodup) :
    bandPerm es a=b ∧ bandPerm es b=a := by
  rw [h.product_exact]
  exact partners _ (pull_nodup h nd) _ _ (by simp)

omit [Finite D] in
/-- In a genuine two-band splice, both gap representatives lead to
the same surviving corner, which is also the successor of the actual
newly joined side in the output band map. This is not just equality
of aggregate boundary weights. -/
theorem splice_common_gap (p : Perm D) (es tail rest : List (D×D))
    (a b x y : D) (nd : (used es).Nodup)
    (hb : Pull p es b y tail) (ha : Pull p tail a x rest)
    (h : AliveInterval p es a b) :
    (faces p es).SameCycle (p a) (p y) ∧
    (faces p es).SameCycle b (p y) ∧
    faces p (rest++[(x,y)]) x=p y := by
  have sy : faces p es b=p y := by
    change p (bandPerm es b)=p y
    rw [(pull_mate hb nd).1]
  have op : (faces p es).SameCycle b (p y) := ⟨1,by simpa using sy⟩
  have np : (used ((rest++[(a,x)])++[(b,y)])).Nodup := by
    have all := hb.used_exact.trans ((ha.used_exact.cons y).cons b)
    have eq := (used_pair_end (rest++[(a,x)]) b y).trans
      (((used_pair_end rest a x).cons y).cons b)
    exact eq.nodup_iff.mpr (all.nodup_iff.mp nd)
  have fresh : (used (rest++[(x,y)])).Nodup := by
    have eq := (used_pair_end (rest++[(a,x)]) b y).trans
      (((used_pair_end rest a x).cons y).cons b)
    have n := eq.nodup_iff.mp np
    have nb := List.nodup_cons.mp n
    have ny := List.nodup_cons.mp nb.2
    have na := List.nodup_cons.mp ny.2
    have nx := List.nodup_cons.mp na.2
    have xy : x≠y := fun h => ny.1 (List.mem_cons_of_mem _ (List.mem_cons.mpr (.inl h.symm)))
    apply (used_pair_end rest x y).nodup_iff.mpr
    exact List.nodup_cons.mpr ⟨by simp [xy,nx.1],
      List.nodup_cons.mpr ⟨fun h => ny.1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)),nx.2⟩⟩

  refine ⟨(interval_gap_same p es a b h).trans op,op,?_⟩
  change p (bandPerm (rest++[(x,y)]) x)=p y
  rw [(partners _ fresh x y (by simp)).1]

omit [Finite D] in
theorem mirrored_turn_cancel {A : Type} [AddCommGroup A] (p : Perm D) (es : List (D×D))
    (a b : D) (h : AliveInterval p es a b) (x y : A) (opp : y = -x) :
    (Quotient.mk _ (p a) : Orbits (faces p es))=Quotient.mk _ b ∧ x+y=0 :=
  ⟨Quotient.sound (interval_gap_same p es a b h),by rw [opp,add_neg_cancel]⟩

#print axioms interval_gap_same
#print axioms splice_common_gap
#print axioms mirrored_turn_cancel
end AK3.SSeven.FreeCap.Dipole
