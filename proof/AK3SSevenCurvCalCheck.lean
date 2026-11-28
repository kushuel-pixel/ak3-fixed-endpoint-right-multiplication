import AK3SSevenCurvCalData
import AK3SSevenCurvCalSound

namespace AK3.SSeven.Curvature
deriving instance DecidableEq for RayTape

def scanCheck (D : Fin 208 → RayTape) (I : Fin 208 → Fin 208) (G : TurnGraph (Fin 208))
    (i j : Fin 208) : Bool :=
  match tapeScan (D i) (D (I j)) with
  | (true, none) => decide ((D i).corner=(D (I j)).corner)
  | (true, some m) => decide (m≤6642) &&
      (if 3432<m then decide ((j,m)∈G.arcs i) else true)
  | _ => false

def tapeCheck (D : Fin 208 → RayTape) (I : Fin 208 → Fin 208) (G : TurnGraph (Fin 208))
    (i : Fin 208) : Bool :=
  decide (D i=makeRayTape (D i).corner) &&
  decide ((D (I i)).corner=reverseRay (D i).corner) &&
  decide ((G.residue i).val=(turnPower (D i).corner 0 % 5).toNat)

theorem scanCheck_sound (D : Fin 208 → RayTape) (I : Fin 208 → Fin 208) (G : TurnGraph (Fin 208))
    (i j : Fin 208)
    (A : tapeCheck D I G i=true)
    (B : tapeCheck D I G j=true)
    (C : tapeCheck D I G (I j)=true)
    (H : scanCheck D I G i j=true) :
    let a := (D i).corner
    let b := (D j).corner
    a=reverseRay b ∨
      (fullTurn a b=false ∧ ∃ m≤(6642:ℤ),
        (∀ k∈lengths a b, ∃ w, weightAt a b k=some w ∧ w≤m) ∧
        (3432<m → (j,m)∈G.arcs i)) := by
  simp only [tapeCheck,Bool.and_eq_true,decide_eq_true_eq] at A B C
  dsimp only
  cases T : tapeScan (D i) (D (I j)) with
  | mk ok r =>
    cases ok <;> cases r <;> simp [scanCheck,T] at H
    case true.none => exact Or.inl (H.trans B.1.2)
    case true.some m =>
      have U := T
      rw [A.1.1,C.1.1,B.1.2] at U
      obtain ⟨_,N,K⟩ := ray_scan_spec _ _ _ U
      refine Or.inr ⟨N,m,H.1,K,?_⟩
      intro h
      exact H.2.resolve_left (not_le.mpr h)

end AK3.SSeven.Curvature
