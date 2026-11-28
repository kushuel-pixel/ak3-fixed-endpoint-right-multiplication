import DiagramMass
namespace AK3.SSeven.Curvature
open scoped BigOperators

/-- Original readings and incidence required for the terminal contradiction.
Face positions here are indexed by their unsigned mass positions, not by
the forward order of a negative face.  This avoids an orientation mismatch.
No compressed chart, lookup, or mass-balance hypothesis is supplied. -/
structure MarkedSphereData {D : Type} [Fintype D] {S : DartPerms D} {R : Retains S}
    [Fintype (KeptDart R)] (M : MarkedRelativeMap S R) (NV NE NF : Nat) where
  connected : S.Connected
  kept : KeptDart R
  exception : Fin NV
  faceSheet : Fin NF → Sheet
  degree : Fin NV → Nat
  factor : Fin NV → Fin 2
  facePosition : (Σ f : Fin NF, Fin (tape (faceSheet f)).masses.size) ≃ D
  vertexPosition : (Σ v : Fin NV, Fin (degree v)) ≃ KeptDart R
  face_read_sheet : ∀ f i, (M.read (facePosition ⟨f,i⟩)).1=faceSheet f
  face_read_index : ∀ f i, rayStart (M.read (facePosition ⟨f,i⟩)) 1=i.val
  vertex_cyclic : ∀ v i, (vertexPosition ⟨v,rayNext i⟩).val=S.vertex (vertexPosition ⟨v,i⟩).val
  vertex_factor : ∀ v i, M.vertex_factor (vertexPosition ⟨v,i⟩).val=factor v
  ordinary_degree : ∀ v, v≠exception → 3≤degree v
  ordinary_phase : ∀ v, v≠exception →
    (∑ i : Fin (degree v), Fin.ofNat 5
      ((turnPower (M.read (vertexPosition ⟨v,i⟩).val) 0 % 5).toNat))=0
  edge_count : Fintype.card (KeptDart R)=2*NE
  euler : (NV:Int)-NE+NF=2
  faces_present : 0<NF

theorem no_marked_relative_sphere {D : Type} [Fintype D] {S : DartPerms D} {R : Retains S}
    [Fintype (KeptDart R)] {M : MarkedRelativeMap S R} {NV NE NF : Nat}
    (Q : MarkedSphereData M NV NE NF) : False := by
  classical
  let F := finiteFirstReturns R
  let charts (v : Fin NV) : VertexChart (Q.factor v) (Q.degree v) :=
    M.vertexChart F (fun i=>Q.vertexPosition ⟨v,i⟩) (Q.factor v) (Q.vertex_factor v) (Q.vertex_cyclic v)
  let mass : D → Int := fun d=>literalDartMass (M.read d)
  have origMass := Equiv.sum_comp Q.facePosition mass
  have facemass (f : Fin NF) (i : Fin (tape (Q.faceSheet f)).masses.size) :
      mass (Q.facePosition ⟨f,i⟩) = faceIndexMass (Q.faceSheet f) i := by
    dsimp only [mass,literalDartMass,faceIndexMass]
    rw [Q.face_read_sheet,Q.face_read_index]
  rw [Fintype.sum_sigma] at origMass
  simp only [facemass,face_index_total] at origMass
  have compressedMass := Equiv.sum_comp Q.vertexPosition
    (fun d=>M.leftOf F d+M.rightOf F (F.reverse d))
  rw [Fintype.sum_sigma] at compressedMass
  change (∑ v, ∑ i,(charts v).weight i) = _ at compressedMass
  have intervalMass := occurrence_mass_preserved F Q.connected ⟨Q.kept.val,Q.kept.property⟩ mass
    (M.leftOf F) (M.rightOf F) (M.actual_interval_mass F)
  have balance : (∑ f,faceMass (Q.faceSheet f))=(∑ v,∑ i,(charts v).weight i) :=
    origMass.trans (intervalMass.symm.trans compressedMass.symm)
  have P : (∑ v,(Q.degree v:Int))=2*(NE:Int) := by
    have C := Fintype.card_congr Q.vertexPosition
    rw [Fintype.card_sigma,Q.edge_count] at C
    simp only [Fintype.card_fin] at C
    exact_mod_cast C
  let A : DiagramAccounting 10000 NV NE NF :=
    { exceptional := Q.exception
      degree := fun v=>Q.degree v
      faceWeight := fun f=>faceMass (Q.faceSheet f)
      vertexWeight := fun v=>∑ i,(charts v).weight i
      faces_present := Q.faces_present
      euler := Q.euler
      degrees_sum := P
      occurrence_balance := balance
      each_face := fun f=>literal_face_strict (Q.faceSheet f)
      ordinary_bound := fun v h=>by
        simpa only [mul_comm (10000:Int)] using ordinary_vertex_chart (charts v)
          (Q.ordinary_degree v h) (Q.ordinary_phase v h)
      exception_bound := by
        simpa only [mul_comm (10000:Int)] using exceptional_vertex_chart (charts Q.exception) }
  exact no_spherical_accounting (by decide) A

#print axioms no_marked_relative_sphere
end AK3.SSeven.Curvature
