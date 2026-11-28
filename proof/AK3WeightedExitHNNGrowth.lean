import AK3WeightedExitHNNLength
import Mathlib.Data.List.Chain
import Mathlib.Tactic.Group

namespace AK3.WeightedExit.HNNLength
open HNNExtension
open HNNExtension.NormalWord
noncomputable section

variable {G : Type*} [Group G] {A B : Subgroup G} (φ : A ≃* B)
variable (d : TransversalPair G A B)

def chainRel (a b : ℤˣ×G) : Prop :=
  a.2 ∈ toSubgroup A B a.1 → a.1=b.1

def Cyclic (s : Letters G) : Prop :=
  s.IsChain (@chainRel G _ A B) ∧
    ∀ a ∈ s.getLast?, ∀ b ∈ s.head?, @chainRel G _ A B a b

def copies (s : List α) : ℕ → List α
  | 0 => []
  | n+1 => copies s n ++ s

private theorem copies_last {s : List α} {a : α} (n : ℕ) (h : a ∈ (copies s n).getLast?) :
    a ∈ s.getLast? := by
  induction n with
  | zero => simp [copies] at h
  | succ n ih =>
    rw [copies,List.getLast?_append] at h
    cases hS : s.getLast?
    · rw [←hS]
      rw [hS] at h
      exact ih h
    · rw [hS] at h
      exact h

private theorem copies_chain (s : Letters G) (hs : @Cyclic G _ A B s) (n : ℕ) :
    (copies s n).IsChain (@chainRel G _ A B) := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    exact ih.append hs.1 (fun a ha b hb => hs.2 a (copies_last n ha) b hb)

private theorem copies_length (s : List α) (n : ℕ) : (copies s n).length=n*s.length := by
  induction n with
  | zero => simp [copies]
  | succ n ih => rw [copies,List.length_append,ih,Nat.succ_mul]

private theorem copies_word (s : Letters G) (n : ℕ) :
    word φ (copies s n)=(word φ s)^n := by
  induction n with
  | zero => simp [copies,word]
  | succ n ih => rw [copies,word_append,ih,pow_succ]

theorem cyclic_grows (s : Letters G) (hs : @Cyclic G _ A B s) (n : ℕ) :
    len φ d ((word φ s)^n)=n*s.length := by
  let rwrd : ReducedWord G A B := ⟨1,copies s n,copies_chain s hs n⟩
  have eval : rwrd.prod φ=(word φ s)^n := by
    change HNNExtension.of (1:G)*word φ (copies s n)=(word φ s)^n
    rw [map_one,one_mul,copies_word]
  rw [←eval,len_reduced]
  exact copies_length s n

private theorem le_of_pow_bound (a b c : ℕ)
    (h : ∀ n : ℕ, n*a≤n*b+c) : a≤b := by
  by_contra hn
  have bb : b+1≤a := by omega
  have mul := Nat.mul_le_mul_left (c+1) bb
  rw [Nat.mul_add,Nat.mul_one] at mul
  have g := h (c+1)
  omega

theorem conjugate_cyclic_length (d : TransversalPair G A B) (s t : Letters G) (hs : @Cyclic G _ A B s) (ht : @Cyclic G _ A B t)
    (c : HNNExtension G A B φ) (h : word φ s=c*word φ t*c⁻¹) :
    s.length=t.length := by
  have hinv : word φ t=c⁻¹*word φ s*(c⁻¹)⁻¹ := by
    rw [h]
    group
  apply Nat.le_antisymm
  · apply le_of_pow_bound _ _ (len φ d c+len φ d c⁻¹)
    intro n
    have g := conjugate_pow_bounded φ d _ _ c h n
    rwa [cyclic_grows φ d s hs n,cyclic_grows φ d t ht n] at g
  · apply le_of_pow_bound _ _ (len φ d c⁻¹+len φ d (c⁻¹)⁻¹)
    intro n
    have g := conjugate_pow_bounded φ d _ _ c⁻¹ hinv n
    rwa [cyclic_grows φ d t ht n,cyclic_grows φ d s hs n] at g

end
open Lean in
run_cmd do
  for d in [``cyclic_grows,``conjugate_cyclic_length] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.WeightedExit.HNNLength
