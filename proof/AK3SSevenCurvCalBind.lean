import AK3SSevenCurvCalPacked
import AK3SSevenCurvAudit

namespace AK3.SSeven.Curvature

theorem calibratedWeight (D : Fin 208 → RayTape) (I : Fin 208 → Fin 208)
    (G : TurnGraph (Fin 208)) (M : Fin 208 → Fin 208 → Option Int)
    (i j : Fin 208) (k : Nat) (w : Int)
    (tapeOK : ∀ i, tapeCheck D I G i=true)
    (pairOK : matrixCheck D I G M i j=true)
    (hk : k∈lengths (D i).corner (D j).corner)
    (hw : weightAt (D i).corner (D j).corner k=some w) :
    ∃ m, M i j=some m ∧ w≤m ∧ m≤6642 ∧ (3432<m → (j,m)∈G.arcs i) := by
  obtain ⟨H,E⟩ := matrixCheck_sound D I G M i j pairOK
  have A := tapeOK i
  have B := tapeOK j
  have C := tapeOK (I j)
  simp only [tapeCheck,Bool.and_eq_true,decide_eq_true_eq] at A B C
  cases T : tapeScan (D i) (D (I j)) with
  | mk ok r =>
    cases ok <;> cases r <;> simp [scanCheck,T] at H
    case true.none =>
      have eqn := H.trans B.1.2
      simp [lengths,eqn] at hk
    case true.some m =>
      have U := T
      rw [A.1.1,C.1.1,B.1.2] at U
      obtain ⟨_,_,K⟩ := ray_scan_spec _ _ _ U
      obtain ⟨z,zEq,L⟩ := K _ hk
      have Q : z=w := Option.some.inj (zEq.symm.trans hw)
      exact ⟨m,by simpa [T] using E,Q ▸ L,H.1,fun h=>H.2.resolve_left (not_le.mpr h)⟩

theorem matrixBound (D : Fin 208 → RayTape) (I : Fin 208 → Fin 208)
    (G : TurnGraph (Fin 208)) (M : Fin 208 → Fin 208 → Option Int)
    (i j : Fin 208) (m : Int) (pairOK : matrixCheck D I G M i j=true)
    (hm : M i j=some m) : m≤6642 := by
  obtain ⟨H,E⟩ := matrixCheck_sound D I G M i j pairOK
  cases T : tapeScan (D i) (D (I j)) with
  | mk ok r =>
    cases ok <;> cases r <;> simp_all [scanCheck]
    
theorem calibratedCapDom (D : Fin 208 → RayTape) (I : Fin 208 → Fin 208)
    (G H : TurnGraph (Fin 208)) (M : Fin 208 → Fin 208 → Option Int)
    (tapeOK : ∀ i, tapeCheck D I H i=true)
    (pairOK : ∀ i j, matrixCheck D I H M i j=true)
    (arc : ∀ i j w, (j,w)∈G.arcs i →
      ∃ k, k∈lengths (D i).corner (D j).corner ∧ weightAt (D i).corner (D j).corner k=some w) :
    (∀ i j w, (j,w)∈G.arcs i → w≤6642) ∧
    (∀ i j w, (j,w)∈G.arcs i → 3432<w → ∃ m, w≤m ∧ (j,m)∈H.arcs i) := by
  have go i j w (h : (j,w)∈G.arcs i) :
      ∃ m, M i j=some m ∧ w≤m ∧ m≤6642 ∧ (3432<m → (j,m)∈H.arcs i) := by
    obtain ⟨k,a,b⟩ := arc i j w h
    exact calibratedWeight D I H M i j k w tapeOK (pairOK i j) a b
  constructor
  · intro i j w h
    obtain ⟨m,_,a,b,_⟩ := go i j w h
    exact a.trans b
  · intro i j w h lo
    obtain ⟨m,_,a,_,b⟩ := go i j w h
    exact ⟨m,a,b (lo.trans_le a)⟩
end AK3.SSeven.Curvature
