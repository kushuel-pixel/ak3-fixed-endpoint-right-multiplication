import Mathlib.GroupTheory.HNNExtension
import Lean.Util.CollectAxioms

namespace AK3.WeightedExit.HNNLength
open HNNExtension
open HNNExtension.NormalWord
noncomputable section

variable {G : Type*} [Group G] {A B : Subgroup G} (φ : A ≃* B)
variable (d : TransversalPair G A B)

def len (a : HNNExtension G A B φ) : ℕ :=
  ((equiv φ d) a).toList.length

private theorem normal_action (a b : HNNExtension G A B φ) :
    equiv φ d (a*b)=a • equiv φ d b := by
  change (a*b) • (empty : NormalWord d)=a • (b • (empty : NormalWord d))
  rw [mul_smul]

theorem len_of_mul (g : G) (a : HNNExtension G A B φ) :
    len φ d (HNNExtension.of g*a)=len φ d a := by
  unfold len
  rw [normal_action,of_smul_eq_smul,group_smul_toList]

private theorem unit_bound (u : ℤˣ) (w : NormalWord d) :
    (unitsSMul φ u w).toList.length≤w.toList.length+1 := by
  rw [unitsSMul]
  split_ifs with c
  · cases w using consRecOn
    · simp [Cancels] at c
    · simp only [unitsSMulWithCancel,consRecOn_cons,group_smul_toList,cons_toList,
        List.length_cons]
      omega
  · simp only [cons_toList,group_smul_toList,List.length_cons,Nat.le_refl]

theorem len_t_mul (u : ℤˣ) (a : HNNExtension G A B φ) :
    len φ d ((HNNExtension.t^(u:ℤ))*a)≤len φ d a+1 := by
  unfold len
  rw [normal_action,t_pow_smul_eq_unitsSMul]
  exact unit_bound φ d _ _

abbrev Letters (G : Type*) := List (ℤˣ × G)

def word (s : Letters G) : HNNExtension G A B φ :=
  (s.map (fun x => HNNExtension.t ^ (x.1 : ℤ) * HNNExtension.of x.2)).prod

theorem word_append (s t : Letters G) : word φ (s++t)=word φ s*word φ t := by
  simp [word,List.prod_append]

theorem word_left_bound (s : Letters G) (a : HNNExtension G A B φ) :
    len φ d (word φ s*a) ≤ len φ d a+s.length := by
  induction s with
  | nil => simp [word]
  | cons p ps ih =>
    have h : word φ (p::ps)*a =
        HNNExtension.t^(p.1:ℤ)*(HNNExtension.of p.2*(word φ ps*a)) := by
      simp [word,mul_assoc]
    rw [h]
    have b := len_t_mul φ d p.1 (HNNExtension.of p.2 * (word φ ps*a))
    rw [len_of_mul] at b
    simp only [List.length_cons]
    omega

theorem subadd (a b : HNNExtension G A B φ) :
    len φ d (a*b)≤len φ d a+len φ d b := by
  let n := equiv φ d a
  have h : HNNExtension.of n.head * word φ n.toList = a := (equiv φ d).left_inv a
  conv_lhs => rw [←h,mul_assoc,len_of_mul]
  have h := word_left_bound φ d n.toList b
  exact h.trans (le_of_eq (Nat.add_comm _ _))

theorem len_reduced (s : ReducedWord G A B) :
    len φ d (s.prod φ)=s.toList.length := by
  have h : ((equiv φ d (s.prod φ)).toReducedWord.prod φ) = s.prod φ :=
    (equiv φ d).left_inv _
  have e := (ReducedWord.map_fst_eq_and_of_prod_eq φ h).1
  simpa only [len,List.length_map] using congrArg List.length e

theorem conjugate_pow_bounded (a b c : HNNExtension G A B φ) (h : a=c*b*c⁻¹) (n : ℕ) :
    len φ d (a^n)≤len φ d (b^n)+(len φ d c+len φ d c⁻¹) := by
  have e : a^n=c*b^n*c⁻¹ := by
    rw [h]
    have z := map_pow (MulAut.conj c).toMonoidHom b n
    exact z.symm
  rw [e]
  have h0 := subadd φ d (c*b^n) c⁻¹
  have h1 := subadd φ d c (b^n)
  omega

end
open Lean in
run_cmd do
  for d in [``len_of_mul,``len_t_mul,``word_left_bound,``subadd,``len_reduced,``conjugate_pow_bounded] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.WeightedExit.HNNLength
