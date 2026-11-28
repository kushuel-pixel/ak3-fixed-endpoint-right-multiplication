import AK3SSevenCurvMass

namespace AK3.SSeven.Curvature
open scoped BigOperators

/-- Numeric facts demanded from an actual compressed relative diagram.
Occurrence counting, diagram construction and corner recognition are
not supplied by this interface. -/
structure DiagramAccounting (D : ℤ) (V E F : Nat) where
  exceptional : Fin V
  degree : Fin V→ℤ
  faceWeight : Fin F→ℤ
  vertexWeight : Fin V→ℤ
  faces_present : 0<F
  euler : (V:ℤ)-E+F=2
  degrees_sum : (∑ v,degree v)=2*(E:ℤ)
  occurrence_balance : (∑ f,faceWeight f)=∑ v,vertexWeight v
  each_face : ∀ f, 2*D<faceWeight f
  ordinary_bound : ∀ v, v≠exceptional → vertexWeight v≤D*(degree v-2)
  exception_bound : vertexWeight exceptional≤D*degree exceptional

theorem DiagramAccounting.face_total {D : ℤ} {V E F : Nat}
    (A : DiagramAccounting D V E F) : 2*D*(F:ℤ)<∑ f,A.faceWeight f := by
  have h : (Finset.univ : Finset (Fin F)).Nonempty := by
    exact ⟨⟨0,A.faces_present⟩,Finset.mem_univ _⟩
  have r := Finset.sum_lt_sum_of_nonempty h (fun i _=>A.each_face i)
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm (F:ℤ)] using r

theorem DiagramAccounting.vertex_total {D : ℤ} {V E F : Nat}
    (A : DiagramAccounting D V E F) : (∑ v,A.vertexWeight v)≤2*D*((E:ℤ)-V+1) := by
  let s : Fin V→ℤ := fun v=> if v=A.exceptional then 2*D else 0
  have W (v : Fin V) : A.vertexWeight v≤D*(A.degree v-2)+s v := by
    by_cases h : v=A.exceptional
    · subst v
      have X := A.exception_bound
      simpa [s,mul_sub,mul_comm D (2:ℤ)] using X
    · simpa [s,h] using A.ordinary_bound v h
  have WS := Finset.sum_le_sum (fun v (_ : v∈Finset.univ)=>W v)
  have R : (∑ v, (D*(A.degree v-2)+s v))=2*D*((E:ℤ)-V+1) := by
    have S : (∑ v,s v)=2*D := by simp [s]
    rw [Finset.sum_add_distrib,S,←Finset.mul_sum,Finset.sum_sub_distrib,A.degrees_sum]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have V2 : (V:ℤ)*2=2*(V:ℤ) := mul_comm _ _
    rw [V2,←mul_sub,←mul_assoc,mul_comm D (2:ℤ),mul_add,mul_one]
  rwa [R] at WS

theorem no_spherical_accounting {D : ℤ} {V E F : Nat}
    (positive : 0<D) (A : DiagramAccounting D V E F) : False :=
  no_spherical_weights D (∑ f,A.faceWeight f) V E F positive A.euler A.face_total
    (A.occurrence_balance.symm ▸ A.vertex_total)

open Lean in
run_cmd do
  for n in [``DiagramAccounting.face_total,``DiagramAccounting.vertex_total,``no_spherical_accounting] do
    unless (← Lean.collectAxioms n).all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {n}"
end AK3.SSeven.Curvature
