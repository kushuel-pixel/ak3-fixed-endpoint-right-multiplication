import FaceOrbits

namespace AK3.SSeven.FreeCap.SewnCount
open Surgery Scaffold Vertex Equiv

noncomputable def opposite {ds : List Cell} {ps : Edges}
    (h : ReductionCap (tape ds ++ [C]) ps) : Equiv.Perm (Place ds) :=
  (placeEquiv ds).trans ((innerOpposite h).trans (placeEquiv ds).symm)

theorem opposite_twice {ds : List Cell} {ps : Edges}
    (h : ReductionCap (tape ds ++ [C]) ps) (p : Place ds) :
    opposite h (opposite h p)=p := by
  simp only [opposite,Equiv.trans_apply,Equiv.apply_symm_apply,inner_sewn_twice,Equiv.symm_apply_apply]

def sign {ds : List Cell} (p : Place ds) : Bool := (fromPlace ds p).val.letter.2

theorem opposite_sign {ds : List Cell} {ps : Edges}
    (h : ReductionCap (tape ds ++ [C]) ps) (p : Place ds) :
    sign (opposite h p) = (!sign p) := by
  change ((placeEquiv ds) (opposite h p)).val.letter.2 = _
  simp only [opposite,Equiv.trans_apply,Equiv.apply_symm_apply]
  exact congrArg Prod.snd (inner_sewn_read h (placeEquiv ds p))

section Edges
variable {D : Type} (A : Equiv.Perm D) (s : D → Bool)
variable (inv : ∀ d, A (A d)=d) (rev : ∀ d, s (A d)=(!s d))

def Pos := {d : D // s d=true}

def edgeRep (d : D) : Pos s :=
  if h : s d=true then ⟨d,h⟩ else ⟨A d,by rw [rev]; cases hs : s d <;> simp_all⟩

include inv in
theorem rep_pair (d : D) : (edgeRep A s rev d).val = (edgeRep A s rev (A d)).val := by
  cases he : s d <;> simp [edgeRep,he,rev,inv]

def edgeSplit : D ≃ Pos s × Bool where
  toFun d := (edgeRep A s rev d,s d)
  invFun e := if e.2 then e.1.val else A e.1.val
  left_inv d := by
    cases he : s d <;> simp [edgeRep,he,inv]
  right_inv := by
    rintro ⟨⟨d,hd⟩,b⟩
    cases b <;> simp [edgeRep,hd,rev,inv]

/-- Edge classes of the actual opposite involution are precisely the
positively signed representatives, one per edge. -/
def edgeEquiv : Orbits A ≃ Pos s where
  toFun := Quotient.lift (edgeRep A s rev) (by
    intro a b e
    obtain ⟨n,hn⟩ := e
    have hp (k : Nat) (d : D) : edgeRep A s rev ((A ^ k) d)=edgeRep A s rev d := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ',Equiv.Perm.mul_apply]
        exact (Subtype.ext (rep_pair A s inv rev _)).symm.trans ih
    have ai : A⁻¹=A := by ext d; apply A.injective; simp [inv]
    have allz : edgeRep A s rev ((A ^ n) a)=edgeRep A s rev a := by
      cases n with
      | ofNat k => exact hp k a
      | negSucc k => rw [zpow_negSucc,←inv_pow,ai]; exact hp (k+1) a
    rw [hn] at allz
    exact allz.symm)
  invFun e := Quotient.mk _ e.val
  left_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | _ d =>
      apply Quotient.sound
      change A.SameCycle (edgeRep A s rev d).val d
      cases h : s d with
      | true => simpa [edgeRep,h] using Equiv.Perm.SameCycle.refl A d
      | false =>
        have e : A.SameCycle (A d) d := ⟨1,by simp [inv]⟩
        simpa [edgeRep,h] using e
  right_inv := by
    rintro ⟨d,h⟩
    apply Subtype.ext
    simp [edgeRep,h]

end Edges

noncomputable def vertexStep {ds : List Cell} {ps : Edges} (h : ReductionCap (tape ds ++ [C]) ps) :
    Equiv.Perm (Place ds) := faceForward ds * opposite h

def endpointGlue {ds : List Cell} {ps : Edges} (h : ReductionCap (tape ds ++ [C]) ps)
    (p q : Place ds) : Prop := faceForward ds (opposite h p) = q

/-- Counting vertex orbits is exactly counting the corner quotient: start
of an oriented side is identified with the end of its glued mate. -/
noncomputable def vertexEquiv {ds : List Cell} {ps : Edges}
    (h : ReductionCap (tape ds ++ [C]) ps) :
    Orbits (vertexStep h) ≃ Quot (endpointGlue h) where
  toFun := Quotient.lift (Quot.mk _) (by
    intro x y e
    obtain ⟨n,_,hn⟩ := Equiv.Perm.SameCycle.exists_pow_eq' e
    have sweep (k : Nat) : Quot.mk (endpointGlue h) ((vertexStep h ^ k) x) = Quot.mk _ x := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ',Equiv.Perm.mul_apply]
        have link : endpointGlue h ((vertexStep h ^ k) x)
            (vertexStep h ((vertexStep h ^ k) x)) := rfl
        exact (Quot.sound link).symm.trans ih
    rw [←hn]
    exact (sweep n).symm)
  invFun := Quot.lift (Quotient.mk _) (by
    intro x y e
    exact Quotient.sound (show (vertexStep h).SameCycle x y from ⟨1,by simpa [vertexStep,endpointGlue] using e⟩))
  left_inv x := Quotient.inductionOn x (fun _ => rfl)
  right_inv x := Quot.inductionOn x (fun _ => rfl)

#print axioms opposite_sign
#print axioms edgeEquiv
#print axioms vertexEquiv
end AK3.SSeven.FreeCap.SewnCount
