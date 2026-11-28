import AK3RestartBandChains

namespace AK3.RestartBands
open AK3.Class31Orbit (fQuot fx fy)
open AK3.RestartCoset
noncomputable section
def w0 (J : Subgroup fQuot) := wAt J gA 0
private theorem band0 (J : Subgroup fQuot) (hL : baseL ≤ J) :
    Cbase J E0 = Cbase J gA + w0 J - Cbase J gB :=
  connector_chain J gA gB 0 (-4) (E0_mem J hL)
def w1 (J : Subgroup fQuot) := wAt J gB 0
private theorem band1 (J : Subgroup fQuot) (hL : baseL ≤ J) :
    Cbase J E1 = Cbase J gB + w1 J - Cbase J gC :=
  connector_chain J gB gC 0 (0) (E1_mem J hL)
def w2 (J : Subgroup fQuot) := wAt J gC 0
private theorem band2 (J : Subgroup fQuot) :
    Cbase J E2 = Cbase J gC + w2 J - Cbase J gD :=
  connector_chain J gC gD 0 (0) (show E2 ∈ J by rw [E2_eq]; exact J.one_mem)
def w3 (J : Subgroup fQuot) := wAt J gB 1
private theorem band3 (J : Subgroup fQuot) (hL : baseL ≤ J) :
    Cbase J E3 = Cbase J gB + w3 J - Cbase J gD :=
  connector_chain J gB gD 1 (3) (E3_mem J hL)
def w4 (J : Subgroup fQuot) := wAt J gA 2
private theorem band4 (J : Subgroup fQuot) :
    Cbase J E4 = Cbase J gA + w4 J - Cbase J gE :=
  connector_chain J gA gE 2 (-4) (show E4 ∈ J by rw [E4_eq]; exact J.one_mem)
def w5 (J : Subgroup fQuot) := wAt J gE 0
private theorem band5 (J : Subgroup fQuot) :
    Cbase J E5 = Cbase J gE + w5 J - Cbase J gB :=
  connector_chain J gE gB 0 (1) (show E5 ∈ J by rw [E5_eq]; exact J.one_mem)
def w6 (J : Subgroup fQuot) := wAt J gB 2
private theorem band6 (J : Subgroup fQuot) :
    Cbase J E6 = Cbase J gB + w6 J - Cbase J gF :=
  connector_chain J gB gF 2 (8) (show E6 ∈ J by rw [E6_eq]; exact J.one_mem)
def w7 (J : Subgroup fQuot) := wAt J gF 0
private theorem band7 (J : Subgroup fQuot) :
    Cbase J E7 = Cbase J gF + w7 J - Cbase J gC :=
  connector_chain J gF gC 0 (-7) (show E7 ∈ J by rw [E7_eq]; exact J.one_mem)
private theorem tree2 (J : Subgroup fQuot) : Cbase J gD = Cbase J gC + w2 J := by
  have e := band2 J
  rw [E2_eq, show Cbase J 1 = 0 from chainAt_one J _] at e
  calc
    _ = (Cbase J gC + w2 J - Cbase J gD) + Cbase J gD := by rw [← e,zero_add]
    _ = _ := by abel
private theorem tree4 (J : Subgroup fQuot) : Cbase J gE = Cbase J gA + w4 J := by
  have e := band4 J
  rw [E4_eq, show Cbase J 1 = 0 from chainAt_one J _] at e
  calc
    _ = (Cbase J gA + w4 J - Cbase J gE) + Cbase J gE := by rw [← e,zero_add]
    _ = _ := by abel
private theorem tree5 (J : Subgroup fQuot) : Cbase J gB = Cbase J gE + w5 J := by
  have e := band5 J
  rw [E5_eq, show Cbase J 1 = 0 from chainAt_one J _] at e
  calc
    _ = (Cbase J gE + w5 J - Cbase J gB) + Cbase J gB := by rw [← e,zero_add]
    _ = _ := by abel
private theorem tree6 (J : Subgroup fQuot) : Cbase J gF = Cbase J gB + w6 J := by
  have e := band6 J
  rw [E6_eq, show Cbase J 1 = 0 from chainAt_one J _] at e
  calc
    _ = (Cbase J gB + w6 J - Cbase J gF) + Cbase J gF := by rw [← e,zero_add]
    _ = _ := by abel
private theorem tree7 (J : Subgroup fQuot) : Cbase J gC = Cbase J gF + w7 J := by
  have e := band7 J
  rw [E7_eq, show Cbase J 1 = 0 from chainAt_one J _] at e
  calc
    _ = (Cbase J gF + w7 J - Cbase J gC) + Cbase J gC := by rw [← e,zero_add]
    _ = _ := by abel
private theorem closures (J : Subgroup fQuot) (hL : baseL ≤ J) :
    Cbase J U = Cbase J E1 - Cbase J E3 ∧
    Cbase J V0 = -Cbase J E0 ∧
    Cbase J W = -Cbase J E1 := by
  have m0 := E0_mem J hL
  have m1 := E1_mem J hL
  have m3 := E3_mem J hL
  constructor
  · rw [U_eq,Cbase_mul_fix J _ _ (J.mul_mem (J.mul_mem m0 m1) (J.inv_mem m3)),
      Cbase_mul_fix J _ _ (J.mul_mem m0 m1),Cbase_mul_fix J E0 E1 m0,
      Cbase_inv_fix J E3 m3, Cbase_inv_fix J E0 m0]
    abel
  constructor
  · rw [V0_eq,Cbase_inv_fix J E0 m0]
  · rw [W_eq,Cbase_mul_fix J _ _ (J.mul_mem m0 (J.inv_mem m1)),
      Cbase_mul_fix J E0 E1⁻¹ m0,Cbase_inv_fix J E1 m1,Cbase_inv_fix J E0 m0]
    abel

theorem seed_chains (J : Subgroup fQuot) (hL : baseL ≤ J) :
    Cbase J U = w1 J + w2 J - w3 J ∧
    Cbase J V0 = -w0 J + w4 J + w5 J ∧
    Cbase J W = -w1 J + w6 J + w7 J := by
  obtain ⟨hU,hV,hW⟩ := closures J hL
  constructor
  · rw [hU,band1 J hL,band3 J hL,tree2 J]; abel
  constructor
  · rw [hV,band0 J hL,tree5 J,tree4 J]; abel
  · rw [hW,band1 J hL,tree7 J,tree6 J]; abel

end
open Lean in
run_cmd do
  let used ← Lean.collectAxioms ``seed_chains
  unless used.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
    throwError m!"Unexpected axioms: {used}"
end AK3.RestartBands
