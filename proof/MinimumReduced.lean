import LiveDescent

namespace AK3.SSeven.FreeCap.LiveBoundary
open Equiv SewnCount Scaffold Surgery BandOverlay Seam CapSchedule ScaffoldBands ComponentCensus
open LiteralMirror
open Anchored (stable)
open SeamBoundary (retained)

theorem literal_sign_distinct (i : Sheet) (s : Bool) :
    faceWord i s≠faceWord i (!s) := by
  fin_cases i <;> cases s <;> decide +kernel

def NoLiteralDipole {ds : List Cell} (es : BandList ds) (live : FaceId ds → Prop) : Prop :=
  ∀ (f g : FaceId ds) (u : Slot f) (i : Sheet) (s : Bool),
    live f → live g →
    Anchored.rowWord f=faceWord i s →
    Anchored.rowWord g=faceWord i (!s) →
    bandPerm es (sideF f u)≠sideG f g u

theorem minimum_is_literal_reduced {ds : List Cell} {p : Perm (Augmented ds)}
    {es : BandList ds} {live : FaceId ds → Prop}
    (pl : Live ds p es live) (min : IsMinimum live) :
    NoLiteralDipole es live := by
  intro f g u i s lf lg hf hg
  have ne : f≠g := by
    intro eq
    subst g
    exact literal_sign_distinct i s (hf.symm.trans hg)
  exact minimum_no_live_dipole pl min f g lf lg ne u i s hf hg

/-- This is reducedness in terms of literal signed faces and reflected
slot indices. Translation to the curvature chart convention is separate. -/
theorem reduced_literal_component (hy : yQ=1) :
    ∃ (ds : List Cell) (p : Perm (Augmented ds)) (es : BandList ds) (live : FaceId ds → Prop)
      (k : Solid p es) (b : Rim p es),
      Live ds p es live ∧ NoLiteralDipole es live ∧
      fTag p (retained ds es) b=k ∧ cornerSum live b≠0 ∧
      (∀ j : Rim p es, fTag p (retained ds es) j=k →
        j≠b → cornerSum live j=0) ∧
      pieceGap p (retained ds es) k=0 ∧
      ∃ j : Place ds, live j.1 ∧ stable j ∧ rimAt p es j=b := by
  obtain ⟨ds,p,es,live,k,b,hl,min,tag,nz,other,planar,port⟩ := minimum_literal_component hy
  exact ⟨ds,p,es,live,k,b,hl,minimum_is_literal_reduced hl min,tag,nz,other,planar,port⟩

#print axioms literal_sign_distinct
#print axioms minimum_is_literal_reduced
#print axioms reduced_literal_component
end AK3.SSeven.FreeCap.LiveBoundary
