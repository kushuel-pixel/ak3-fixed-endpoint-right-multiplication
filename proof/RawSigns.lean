import MarkedSphere
namespace AK3.SSeven.Curvature
set_option maxHeartbeats 5000000
set_option maxRecDepth 8500

def flipFactor (f : Fin 2) : Fin 2 := if f=0 then 1 else 0

theorem flipFactor_invol (f : Fin 2) : flipFactor (flipFactor f)=f := by fin_cases f <;> decide +kernel

theorem fixed_step_factors (f : Sheet) (b : Bool) :
    ∀ i : Fin (relator f).length,
      factorAt (advanceCorner (f,i.val,b) 1) = (factorAt (f,i.val,b)).map flipFactor := by
  fin_cases f <;> cases b <;> decide +kernel

theorem factor_after_step {c : Corner} (h : supportedCorner c) :
    factorAt (advanceCorner c 1)=(factorAt c).map flipFactor := by
  obtain ⟨f,p,b⟩ := c
  exact fixed_step_factors f b ⟨p,h⟩

theorem supported_has_factor {c : Corner} (h : supportedCorner c) :
    ∃ f, factorAt c=some f := by
  unfold factorAt
  change c.2.1 < (relator c.1).length at h
  rw [getElem?_pos (relator c.1) c.2.1 h]
  exact ⟨_,rfl⟩

theorem factor_same_from_raw_opposite {D : Type} {S : DartPerms D}
    (c : D → Corner) (support : ∀ d, supportedCorner (c d))
    (fwd : ∀ d, c (S.forward d)=advanceCorner (c d) 1)
    (opp : ∀ d, factorAt (c (S.opposite d))=(factorAt (c d)).map flipFactor)
    (d : D) : factorAt (c (S.vertex d)) = factorAt (c d) := by
  unfold DartPerms.vertex
  rw [fwd,factor_after_step (support (S.opposite d)),opp]
  cases e : factorAt (c d) <;> simp [flipFactor_invol]

/-- Factor labels need not be supplied separately on vertices. The raw
opposite-edge sign law and the actual alternating relators determine them. -/
def signedMarkedMap {D : Type} {S : DartPerms D} {R : Retains S}
    (c : D → Corner) (support : ∀ d, supportedCorner (c d))
    (fwd : ∀ d, c (S.forward d)=advanceCorner (c d) 1)
    (period : ∀ d, alongDarts S d (faceSize (c d))=d)
    (opp : ∀ d, factorAt (c (S.opposite d))=(factorAt (c d)).map flipFactor)
    (reduced : ∀ d, c d≠reverseRay (c (S.vertex d)))
    (coeff : ∀ d, ¬R.keep d → (turnPower (c d) 0+turnPower (c (S.vertex d)) 0)%5=0) :
    MarkedRelativeMap S R where
  read := c
  support := support
  face_step := fwd
  face_period := period
  vertex_factor d := (factorAt (c d)).getD 0
  factor_at d := by
    obtain ⟨f,w⟩ := supported_has_factor (support d)
    simp [w]
  factor_same d := congrArg (fun o : Option (Fin 2)=>o.getD 0)
    (factor_same_from_raw_opposite c support fwd opp d)
  reduced_edge := reduced
  cancel_at_removed := coeff

#print axioms factor_same_from_raw_opposite
#print axioms signedMarkedMap
end AK3.SSeven.Curvature
