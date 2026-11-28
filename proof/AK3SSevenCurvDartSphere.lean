import AK3SSevenCurvDartCounts
import AK3SSevenCurvDartChart
import AK3SSevenCurvDiagram

namespace AK3.SSeven.Curvature
open scoped BigOperators

def faceIndexMass (f : Sheet) (i : Fin (tape f).masses.size) : Int :=
  (tape f).masses[i.val]?.getD 0

theorem face_index_total (f : Sheet) :
    (∑ i,faceIndexMass f i)=faceMass f := by
  fin_cases f <;> decide +kernel

/-- Explicit geometric interface remaining after the finite dart and
turn proofs. Incidence is supplied as occurrence bijections, not as
an assumed equality of the two global weight sums. -/
structure ChartedSphere {D : Type} [Fintype D] {S : DartPerms D} {R : Retains S}
    [Fintype (KeptDart R)] (F : FirstReturns R) (NV NE NF : Nat) where
  connected : S.Connected
  exception : Fin NV
  retained_exception : KeptDart R
  faceSheet : Fin NF→Sheet
  degree : Fin NV→Nat
  factor : Fin NV→Fin 2
  charts : ∀ v, VertexChart (factor v) (degree v)
  facePosition : (Σ f : Fin NF, Fin (tape (faceSheet f)).masses.size) ≃ D
  vertexPosition : (Σ v : Fin NV, Fin (degree v)) ≃ KeptDart R
  face_cyclic : ∀ f i, facePosition ⟨f,rayNext i⟩=S.forward (facePosition ⟨f,i⟩)
  vertex_cyclic : ∀ v i, vertexPosition ⟨v,rayNext i⟩=F.compressed.vertex (vertexPosition ⟨v,i⟩)
  mass : D→Int
  left : KeptDart R→Int
  right : KeptDart R→Int
  face_mass : ∀ f i, mass (facePosition ⟨f,i⟩)=faceIndexMass (faceSheet f) i
  interval_mass : ∀ d, left d+right d=∑ i : Fin (F.len d),mass (alongDarts S d.val i.val)
  vertex_mass : ∀ v i, (charts v).weight i=
    left (vertexPosition ⟨v,i⟩)+right (F.reverse (vertexPosition ⟨v,i⟩))
  ordinary_degree : ∀ v, v≠exception→3≤degree v
  ordinary_phase : ∀ v, v≠exception→(∑ i,Fin.ofNat 5 ((turnPower ((charts v).read i) 0 % 5).toNat))=0
  edge_count : Fintype.card (KeptDart R)=2*NE
  euler : (NV:Int)-NE+NF=2
  faces_present : 0<NF

theorem charted_sphere_mass {D : Type} [Fintype D] {S : DartPerms D} {R : Retains S}
    [Fintype (KeptDart R)] {F : FirstReturns R} {NV NE NF : Nat}
    (M : ChartedSphere F NV NE NF) :
    (∑ f, faceMass (M.faceSheet f))=(∑ v,∑ i,(M.charts v).weight i) := by
  classical
  have K : ∃ a,R.keep a := ⟨M.retained_exception.val,M.retained_exception.property⟩
  have A := M.facePosition.sum_comp M.mass
  have B := M.vertexPosition.sum_comp (fun d => M.left d+M.right (F.reverse d))
  rw [Fintype.sum_sigma] at A B
  simp only [M.face_mass,face_index_total] at A
  simp only [←M.vertex_mass] at B
  exact A.trans ((occurrence_mass_preserved F M.connected K M.mass M.left M.right M.interval_mass).symm.trans B.symm)

theorem no_charted_sphere {D : Type} [Fintype D] {S : DartPerms D} {R : Retains S}
    [Fintype (KeptDart R)] {F : FirstReturns R} {NV NE NF : Nat}
    (M : ChartedSphere F NV NE NF) : False := by
  classical
  have P : (∑ v,(M.degree v:Int))=2*(NE:Int) := by
    have C := Fintype.card_congr M.vertexPosition
    rw [Fintype.card_sigma, M.edge_count] at C
    simp only [Fintype.card_fin] at C
    exact_mod_cast C
  let A : DiagramAccounting 10000 NV NE NF :=
    { exceptional := M.exception
      degree := fun v => (M.degree v:Int)
      faceWeight := fun f => faceMass (M.faceSheet f)
      vertexWeight := fun v => ∑ i,(M.charts v).weight i
      faces_present := M.faces_present
      euler := M.euler
      degrees_sum := P
      occurrence_balance := charted_sphere_mass M
      each_face := fun f=>literal_face_strict (M.faceSheet f)
      ordinary_bound := fun v h=>by
        simpa only [mul_comm (10000:Int)] using ordinary_vertex_chart (M.charts v)
          (M.ordinary_degree v h) (M.ordinary_phase v h)
      exception_bound := by
        simpa only [mul_comm (10000:Int)] using exceptional_vertex_chart (M.charts M.exception) }
  exact no_spherical_accounting (by decide) A

end AK3.SSeven.Curvature
