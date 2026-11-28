import AK3RestartLastTwoLabelTrace
import AK3RestartLastTwoWeights

namespace AK3.RestartLastTwo.SeedKernel
open AK3.Class31Orbit (fQuot fPi)
open AK3.RestartCoset AK3.RestartBands AK3.RestartPorts AK3.RestartFine AK3.RestartFamily
open AK3.RestartPointLabels AK3.RestartLastTwo.LabelTrace AK3.RestartLastTwo.Weights AK3.RestartLastTwo.AffineLabels
noncomputable section
variable (J : Subgroup fQuot)

theorem plus_seed (hL : baseL ≤ J) (hp : J ≠ ⊤) (disj : vertexLine J 0 ≠ vertexLine J 1)
    (hd : departure J 5 = departure J 1) :
    Quiet J (weight J true) (P 1) ∧ Quiet J (weight J true) (Q 1) := by
  have v (i : Fin 11) := exact_values J hL hp disj true hd i
  have v0 : weight J true (departure J 0) = reflect := v 0
  have v1 : weight J true (departure J 1) = 1 := v 1
  have v2 : weight J true (departure J 2) = 1 := v 2
  have v3 : weight J true (departure J 3) = 1 := v 3
  have v4 : weight J true (departure J 4) = translate := v 4
  have v5 : weight J true (departure J 5) = 1 := v 5
  have v6 : weight J true (departure J 6) = reflect*translate := v 6
  have v7 : weight J true (departure J 7) = 1 := v 7
  have v8 : weight J true (departure J 8) = 1 := v 8
  have v9 : weight J true (departure J 9) = 1 := v 9
  have v10 : weight J true (point J 0 0) = 1 := v 10
  have hi := seed_images 1
  refine ⟨⟨hL hi.1,?_⟩,⟨hL hi.2,?_⟩⟩
  · rw [p_label J _ hL,v0,v1,v4,v5,v6]
    rw [zpow_one]
    group
  · rw [q_label J _ hL,v2,v3,v10,v7,v8,v9,v1]
    rw [zpow_neg_one]
    group

theorem minus_seed (hL : baseL ≤ J) (hp : J ≠ ⊤) (disj : vertexLine J 0 ≠ vertexLine J 1)
    (hd : departure J 5 = departure J 0) :
    Quiet J (weight J false) (P (-1)) ∧ Quiet J (weight J false) (Q (-1)) := by
  have v (i : Fin 11) := exact_values J hL hp disj false hd i
  have v0 : weight J false (departure J 0) = 1 := v 0
  have v1 : weight J false (departure J 1) = reflect := v 1
  have v2 : weight J false (departure J 2) = 1 := v 2
  have v3 : weight J false (departure J 3) = reflect := v 3
  have v4 : weight J false (departure J 4) = translate := v 4
  have v5 : weight J false (departure J 5) = 1 := v 5
  have v6 : weight J false (departure J 6) = reflect*translate := v 6
  have v7 : weight J false (departure J 7) = 1 := v 7
  have v8 : weight J false (departure J 8) = 1 := v 8
  have v9 : weight J false (departure J 9) = 1 := v 9
  have v10 : weight J false (point J 0 0) = 1 := v 10
  have hi := seed_images (-1)
  refine ⟨⟨hL hi.1,?_⟩,⟨hL hi.2,?_⟩⟩
  · rw [p_label J _ hL,v0,v1,v4,v5,v6]
    rw [zpow_neg_one]
    group
  · rw [q_label J _ hL,v2,v3,v10,v7,v8,v9,v1]
    rw [neg_neg,zpow_one]
    group

end
open Lean in
run_cmd do
  for d in [``plus_seed,``minus_seed] do
    let as ← Lean.collectAxioms d
    unless as.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {as}"
end AK3.RestartLastTwo.SeedKernel
