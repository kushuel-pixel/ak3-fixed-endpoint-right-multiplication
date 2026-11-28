import VertexCoordinatesChosen

namespace AK3.SSeven.FreeCap.RawChart
open Equiv SewnCount Scaffold Surgery BandOverlay BandDeletion Seam CapSchedule ScaffoldBands SlotPrune Switch ComponentCensus
open LiveBoundary
open SeamBoundary (retained)
open Curvature hiding tape
theorem int_turn_fin5 (a : Int) :
    (a : ZMod 5) = (Fin.ofNat 5 ((a%5).toNat) : Fin 5) := by
  apply ZMod.val_injective 5
  have h := ZMod.val_intCast (n:=5) a
  have pos : 0≤a%5 := Int.emod_nonneg _ (by decide)
  have lt : a%5<5 := Int.emod_lt_of_pos _ (by decide)
  change (a : ZMod 5).val = ((a%5).toNat)%5
  have e := congrArg Int.toNat h
  rw [Int.toNat_natCast] at e
  exact e.trans (Nat.mod_eq_of_lt (by omega)).symm

open scoped Classical BigOperators
variable {ds : List Cell} {p : Perm (Augmented ds)}
  {es : BandList ds} {live : FaceId ds → Prop}
variable (s : Live ds p es live) (k : Solid p es) (e : Orbits (chosenVertex s k))

noncomputable def vertexRimFiber (o : RetainedVertex s k e) :
    Fiber (selectedVertexTag s k e) o ≃
      {q : LiveStable live // rimAt p es q.val=chosenRim s k o.val} := by
  let b := chosenRim s k o.val
  let f (d : Fiber (selectedVertexTag s k e) o) :
      {q : LiveStable live // rimAt p es q.val=b} :=
    ⟨d.val.val.val,congrArg (chosenRim s k ∘ Subtype.val) d.property⟩
  apply Equiv.ofBijective f
  constructor
  · intro d x q
    have h : d.val.val.val=x.val.val.val :=
      congrArg (fun z : {q : LiveStable live // rimAt p es q.val=b}=>z.val) q
    exact Subtype.ext (Subtype.ext (Subtype.ext h))
  · rintro ⟨q,hq⟩
    have tag : dartTag p es q=k :=
      (congrArg (fTag p (retained ds es)) hq).trans (chosen_rim_tag s k o.val)
    let d : ChosenDart p es live k := ⟨q,tag⟩
    have h : chosenRim s k (vertexClass s k d)=chosenRim s k o.val := hq
    have v := chosen_rim_inj s k h
    have base := vertexBase_prop s k e o
    have keep := (keep_constant_on_class s k e _ d (base.1.trans v.symm)).mp base.2
    exact ⟨⟨⟨d,keep⟩,Subtype.ext v⟩,rfl⟩

theorem geometric_phase_sum (o : RetainedVertex s k e) :
    (∑ i : Fin (vertexWidth s k e o),
      (↑(turnPower (chartRead (geometricVertexPosition s k e ⟨o,i⟩).val.val.val) 0) : ZMod 5)) =
      phaseOnRim (chosenRim s k o.val) live := by
  let q := fun a : LiveStable live => (↑(turnPower (chartRead a.val) 0) : ZMod 5)
  let P := fun a : LiveStable live => rimAt p es a.val=chosenRim s k o.val
  let G := (chosenVertexIndex s k e o).trans (vertexRimFiber s k e o)
  let _ := Fintype.ofFinite (LiveStable live)
  let I := Fintype.ofFinite (Subtype P)
  have eq := G.sum_comp (fun a : Subtype P => q a.val)
  change (∑ i, (↑(turnPower (chartRead (geometricVertexPosition s k e ⟨o,i⟩).val.val.val) 0) :
    ZMod 5))=∑ a : Subtype P,q a.val at eq
  rw [eq]
  have sum := Finset.sum_subtype (p:=P) (F:=I) (Finset.univ.filter P)
    (fun a=>by simp only [Finset.mem_filter,Finset.mem_univ,true_and]) q
  rw [←sum,Finset.sum_filter]
  rfl

theorem geometric_ordinary_phase
    (zero : ∀ o, o≠e → phaseOnRim (chosenRim s k o) live=0)
    (o : RetainedVertex s k e) (ord : o.val≠e) :
    (∑ i : Fin (vertexWidth s k e o),
      Fin.ofNat 5 ((turnPower (chartRead (geometricVertexPosition s k e ⟨o,i⟩).val.val.val) 0 % 5).toNat))=0 := by
  have eq := geometric_phase_sum s k e o
  rw [zero _ ord] at eq
  change (∑ i : Fin (vertexWidth s k e o),
    (Fin.ofNat 5 ((turnPower (chartRead (geometricVertexPosition s k e ⟨o,i⟩).val.val.val) 0 % 5).toNat) : ZMod 5))=0
  calc
    _ = ∑ i : Fin (vertexWidth s k e o),
      (↑(turnPower (chartRead (geometricVertexPosition s k e ⟨o,i⟩).val.val.val) 0) : ZMod 5) := by
      apply Finset.sum_congr rfl
      intro i _
      exact (int_turn_fin5 _).symm
    _ = 0 := eq

#print axioms geometric_phase_sum
#print axioms geometric_ordinary_phase
end AK3.SSeven.FreeCap.RawChart
