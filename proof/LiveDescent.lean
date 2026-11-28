import LiveSurgery

namespace AK3.SSeven.FreeCap.LiveBoundary
open Equiv SewnCount Scaffold Surgery BandOverlay Seam CapSchedule ScaffoldBands Dipole BandDeletion Switch SlotPrune
open LiteralMirror ReducedPreparation
open Anchored (exceptionRow stable)

variable {ds : List Cell} {p : Perm (Augmented ds)} {es : BandList ds}
  {live : FaceId ds → Prop}

theorem outside_live_pair {rest out : BandList ds}
    (f g : FaceId ds) (u : Slot f)
    (opp : Anchored.rowWord g=FreeGroup.invRev (Anchored.rowWord f))
    (non : literalPairs f g u≠[])
    (pull : Pull p es (sideF f u) (sideG f g u) rest)
    (steps : Suppression (liveAway p f g * pairedRotation (boxesOf f g u))
      (literalPairs f g u) rest out)
    (d : Outside (boxesOf f g u)) :
    d.val∈used out ↔ d.val∈used es := by
  have h := suppression_preserves_other_ports steps d.val
    (fun m => d.property (tasks_in_removed f g u opp non d.val m))
  have x : d.val≠sideF f u := by
    intro z
    apply d.property
    rw [exact_removed_support f g u opp non,z]
    exact .inl ((clock_mem f _).mpr ⟨u,rfl⟩)
  have y : d.val≠sideG f g u := by
    intro z
    apply d.property
    rw [exact_removed_support f g u opp non,z]
    exact .inr ((clock_mem g _).mpr ⟨reverseSlot f g u,rfl⟩)
  rw [h,pull.used_exact.mem_iff]
  simp [x,y]

theorem live_dipole_decreases (pl : Live ds p es live)
    (f g : FaceId ds) (lf : live f) (lg : live g) (ne : f≠g) (u : Slot f) (i : Sheet) (s : Bool)
    (hf : Anchored.rowWord f=faceWord i s) (hg : Anchored.rowWord g=faceWord i (!s))
    (shared : bandPerm es (sideF f u)=sideG f g u) :
    ∃ out : BandList ds,
      Live ds (liveAway p f g) out (fun a => live a ∧ keepRows f g a) ∧
      liveCount (fun a => live a ∧ keepRows f g a) < liveCount live := by
  obtain ⟨rest,out,nd,gone,pull,steps,sign,z,_⟩ := remove_live_pair pl f g lf lg ne u i s hf hg shared
  have opp : Anchored.rowWord g=FreeGroup.invRev (Anchored.rowWord f) := by rw [hg,hf,switch_face]
  have non := actual_tasks_nonempty f g u i s hf hg
  have fix : ∀ d∈nested (boxesOf f g u), liveAway p f g d=d :=
    fun d h => liveAway_fixes pl ne lf lg d ((exact_removed_support f g u opp non d).mp h)
  have ee : gap (liveAway p f g) out=0 :=
    padded_from_pruned (liveAway p f g) _ out nd fix gone z
  have unchanged := outside_live_pair f g u opp non pull steps
  have keep (j : Place ds) : (Sum.inr j : Augmented ds)∈used out ↔ live j.1 ∧ keepRows f g j.1 := by
    constructor
    · intro m
      have outJ := fun h => gone (.inr j) h m
      have row := (outside_inner_iff f g u opp non j).mp outJ
      exact ⟨(pl.inner j).mp ((unchanged ⟨.inr j,outJ⟩).mp m),row⟩
    · intro hj
      exact (unchanged ⟨.inr j,(outside_inner_iff f g u opp non j).mpr hj.2⟩).mpr
        ((pl.inner j).mpr hj.1)
  have a (v : Surgery.Boundary ds × Bool) : (Sum.inl v : Augmented ds) ∉ used out := by
    intro mem
    let d : Outside (boxesOf f g u) := ⟨.inl v,by
      rw [exact_removed_support f g u opp non]
      rintro (a|b)
      · obtain ⟨_,c⟩ := (clock_mem f _).mp a
        cases c
      · obtain ⟨_,c⟩ := (clock_mem g _).mp b
        cases c⟩
    exact pl.noAux v ((unchanged d).mp mem)
  refine ⟨out,⟨nd,ee,sign,keep,a,?_,pl.exception,literal_face_not_exception f i s hf,literal_face_not_exception g i (!s) hg⟩,live_count_drop lf⟩
  intro j hj
  exact (liveAway_other j hj.2).trans (pl.step j hj.1)

theorem minimum_no_live_dipole (pl : Live ds p es live) (min : IsMinimum live)
    (f g : FaceId ds) (lf : live f) (lg : live g) (ne : f≠g) (u : Slot f) (i : Sheet) (s : Bool)
    (hf : Anchored.rowWord f=faceWord i s) (hg : Anchored.rowWord g=faceWord i (!s)) :
    bandPerm es (sideF f u)≠sideG f g u := by
  intro shared
  obtain ⟨out,hl,strict⟩ := live_dipole_decreases pl f g lf lg ne u i s hf hg shared
  exact (Nat.not_lt_of_ge (min _ _ _ hl)) strict

#print axioms live_dipole_decreases
#print axioms minimum_no_live_dipole
end AK3.SSeven.FreeCap.LiveBoundary
