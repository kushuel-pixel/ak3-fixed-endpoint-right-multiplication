import AK3TerminalAffineExact

namespace AK3.Terminal.Affine
open AK3.Class31Orbit (fQuot fx)
open AK3.LeadingN (height height_conj)
open AK3.RestartExit (degree)
noncomputable section

private theorem height_mul {G : Type*} [Group G] (χ : G→*Multiplicative ℤ) (a b : G) :
    height χ (a*b)=height χ a+height χ b := congrArg Multiplicative.toAdd (χ.map_mul a b)

private theorem height_inv {G : Type*} [Group G] (χ : G→*Multiplicative ℤ) (a : G) :
    height χ a⁻¹= -height χ a := congrArg Multiplicative.toAdd (χ.map_inv a)

theorem word_height (w : List ℤ) : height degree (word w)=(w.length:ℤ) := by
  induction w with
  | nil => simp [word,height]
  | cons a t ih =>
    rw [word,height_mul,AK3.RawCN.xy_height,ih,List.length_cons]
    omega

theorem row_conj {G : Type*} [Group G] (χ : G→*Multiplicative ℤ) (z g c : G)
    (h : RowGood χ z g) : RowGood χ z (c*g*c⁻¹) := by
  obtain ⟨b,hb⟩ := h
  unfold RowGood
  rw [height_conj]
  refine ⟨c*b,?_⟩
  calc
    _ = c*(b*z^(height χ g)*b⁻¹)*c⁻¹ := congrArg (fun u => c*u*c⁻¹) hb
    _ = _ := by group

theorem row_conj_iff {G : Type*} [Group G] (χ : G→*Multiplicative ℤ) (z g c : G) :
    RowGood χ z (c*g*c⁻¹) ↔ RowGood χ z g := by
  constructor
  · intro h
    have h' := row_conj χ z _ c⁻¹ h
    have eq : c⁻¹*(c*g*c⁻¹)*(c⁻¹)⁻¹=g := by group
    rwa [eq] at h'
  · exact row_conj χ z g c

theorem row_inv {G : Type*} [Group G] (χ : G→*Multiplicative ℤ) (z g : G)
    (h : RowGood χ z g) : RowGood χ z g⁻¹ := by
  obtain ⟨b,hb⟩ := h
  unfold RowGood
  rw [height_inv,zpow_neg]
  refine ⟨b,?_⟩
  have h' := congrArg Inv.inv hb
  calc
    _ = (b*z^(height χ g)*b⁻¹)⁻¹ := h'
    _ = _ := by group

theorem row_inv_iff {G : Type*} [Group G] (χ : G→*Multiplicative ℤ) (z g : G) :
    RowGood χ z g⁻¹ ↔ RowGood χ z g := by
  constructor
  · intro h
    simpa only [inv_inv] using row_inv χ z g⁻¹ h
  · exact row_inv χ z g

theorem word_row_iff (w : List ℤ) (hm : 0<w.length) :
    RowGood degree fx (word w) ↔ D w.length∣sum w := by
  unfold RowGood
  rw [word_height]
  simp only [zpow_natCast]
  exact conjugacy_iff w hm

/-- The input must exhibit the actual representative (up to conjugacy)
of either sign. No normalization oracle or assumed classification. -/
theorem signed_row_iff (g c : fQuot) (w : List ℤ) (hm : 0<w.length) (pos : Bool)
    (hg : g=c*(if pos then word w else (word w)⁻¹)*c⁻¹) :
    RowGood degree fx g ↔ D w.length∣sum w := by
  rw [hg,row_conj_iff]
  cases pos
  · change RowGood degree fx (word w)⁻¹ ↔ _
    rw [row_inv_iff]
    exact word_row_iff w hm
  · exact word_row_iff w hm

theorem two_formula (a b : ℤ) :
    RowGood degree fx (word [a,b]) ↔ (7:ℤ)∣4*a+3*b := by
  have e := word_row_iff [a,b] (by simp)
  have form : sum [a,b]=4*a+3*b := by simp [sum]
  have d : D ([a,b]:List ℤ).length=7 := by change D 2=7; decide
  rwa [d,form] at e

theorem three_formula (a b c : ℤ) :
    RowGood degree fx (word [a,b,c]) ↔ (37:ℤ)∣16*a+12*b+9*c := by
  have e := word_row_iff [a,b,c] (by simp)
  have form : sum [a,b,c]=16*a+12*b+9*c := by simp [sum]; ring
  have d : D ([a,b,c]:List ℤ).length=37 := by change D 3=37; decide
  rwa [d,form] at e

theorem seven_and_37_controls :
    RowGood degree fx (word [1,1]) ∧ ¬RowGood degree fx (word [1,0]) ∧
    RowGood degree fx (word [1,1,1]) ∧ ¬RowGood degree fx (word [1,1,0]) := by
  rw [two_formula,two_formula,three_formula,three_formula]
  decide +kernel

end
open Lean in
run_cmd do
  for d in [``word_height,``row_conj_iff,``row_inv_iff,``signed_row_iff,
    ``two_formula,``three_formula,``seven_and_37_controls] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"

end AK3.Terminal.Affine
