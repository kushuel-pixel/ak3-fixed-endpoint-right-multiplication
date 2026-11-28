import AK3Class31Map
import AK3Class31Shear
import Lean.Elab.BuiltinEvalCommand
import Lean.Util.CollectAxioms

namespace AK3.Class31Orbit
open Verify.AtomicSemantics
open AK3.Class31Route AK3.Class31Entry AK3.Class31Shear

def fNormal : Subgroup Verify.F := Subgroup.normalClosure ({f} : Set Verify.F)
instance : fNormal.Normal := Subgroup.normalClosure_normal
abbrev fQuot := Verify.F ⧸ fNormal
def fPi : Verify.F →* fQuot := QuotientGroup.mk' fNormal
def fx : fQuot := fPi Verify.x
def fy : fQuot := fPi Verify.y

theorem f_relation : fx⁻¹ * fy^(3 : ℤ) * fx = fy^(4 : ℤ) := by
  have hf : fPi f = 1 := (QuotientGroup.eq_one_iff f).2
    (Subgroup.subset_normalClosure (Set.mem_singleton f))
  rw [f_word] at hf
  simp only [map_inv,map_mul,map_pow] at hf
  change fx⁻¹ * fy^(3 : ℕ) * fx * (fy⁻¹)^(4 : ℕ) = 1 at hf
  simp only [zpow_ofNat]
  calc
    fx⁻¹ * fy^(3 : ℕ) * fx =
        (fx⁻¹ * fy^(3 : ℕ) * fx * (fy⁻¹)^(4 : ℕ)) * fy^(4 : ℕ) := by group
    _ = fy^(4 : ℕ) := by rw [hf,one_mul]

theorem f_inner_x (p : ℤ) :
    fy^(3*p) * fx * (fy^(3*p))⁻¹ = fx * fy^p := by
  have hz : fx⁻¹ * fy^(3*p) * fx = fy^(4*p) := by
    rw [zpow_mul,zpow_mul]
    have he := map_zpow (MulAut.conj fx⁻¹).toMonoidHom (fy^(3 : ℤ)) p
    change fx⁻¹ * (fy^(3 : ℤ))^p * (fx⁻¹)⁻¹ =
      (fx⁻¹ * fy^(3 : ℤ) * (fx⁻¹)⁻¹)^p at he
    simpa only [inv_inv,f_relation] using he
  calc
    fy^(3*p) * fx * (fy^(3*p))⁻¹ =
        fx * ((fx⁻¹ * fy^(3*p) * fx) * (fy^(3*p))⁻¹) := by group
    _ = fx * fy^p := by
      rw [hz, ← zpow_neg, ← zpow_add, show 4*p + -(3*p) = p by omega]

theorem f_semiconj (p : ℤ) (w : Verify.F) :
    fPi (shear p w) = fy^(3*p) * fPi w * (fy^(3*p))⁻¹ := by
  let A := fPi.comp (shear p)
  let B := (MulAut.conj (fy^(3*p))).toMonoidHom.comp fPi
  have h : ∀ j : Fin 2, A (FreeGroup.of j) = B (FreeGroup.of j) := by
    intro j
    fin_cases j
    · change fPi (shear p Verify.x) = fy^(3*p) * fx * (fy^(3*p))⁻¹
      rw [shear_x,map_mul,map_zpow]
      exact (f_inner_x p).symm
    · change fPi (shear p Verify.y) = fy^(3*p) * fy * (fy^(3*p))⁻¹
      rw [shear_y]
      change fy = fy^(3*p) * fy * (fy^(3*p))⁻¹
      group
  exact (FreeGroup.lift_unique A h).trans
    (FreeGroup.lift_unique (f := fun j => B (FreeGroup.of j)) B (fun _ => rfl)).symm

def s : Verify.F := (evalState S).2

theorem return_S (p : ℤ) : Reach (AK3.Class31Map.state (shear p) (evalState S)) (evalState S) := by
  let a := Verify.y^(-p)
  change Reach (shear p f,shear p s) (f,s)
  have h₁ : Reach (shear p f,shear p s) (f,shear p s) := by
    obtain ⟨u,hu⟩ := AK3.FixedRelatorMoves.conj_first a⁻¹ (shear p f) (shear p s)
    have he : a⁻¹ * shear p f * (a⁻¹)⁻¹ = f := by
      rw [shear_f]
      change a⁻¹ * (a * f * a⁻¹) * (a⁻¹)⁻¹ = f
      group
    exact ⟨u,by rw [hu,he]⟩
  let b := Verify.y^(3*p)
  let v := b⁻¹ * shear p s * b
  have h₂ : Reach (f,shear p s) (f,v) := by
    have h := AK3.Class31Map.conj_second b⁻¹ f (shear p s)
    rw [inv_inv] at h
    exact h
  have hv : fPi v = fPi s := by
    unfold v
    simp only [map_mul,map_inv]
    rw [f_semiconj]
    have hb : fPi b = fy^(3*p) := map_zpow fPi Verify.y (3*p)
    rw [hb]
    group
  have hn : s*v⁻¹ ∈ fNormal := by
    apply (QuotientGroup.eq_one_iff _).1
    change fPi (s*v⁻¹) = 1
    rw [map_mul,map_inv,hv,mul_inv_cancel]
  have h₃ : Reach (v,f) (s,f) := by
    obtain ⟨ms,hms⟩ := AK3.FixedRelatorMoves.normalClosure_left f (s*v⁻¹) v hn
    have he : (s*v⁻¹)*v = s := by group
    exact ⟨ms,by rw [hms,he]⟩
  exact reach_trans h₁ (reach_trans h₂ (reach_trans (reach_swap f v)
    (reach_trans h₃ (reach_swap s f))))

theorem S_to_shear_S (p : ℤ) :
    Reach (evalState S) (AK3.Class31Map.state (shear p) (evalState S)) := reach_symm (return_S p)

open Lean in
run_cmd do
  for n in [``f_relation,``f_semiconj,``return_S,``S_to_shear_S] do
    let used ← Lean.collectAxioms n
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.Class31Orbit
