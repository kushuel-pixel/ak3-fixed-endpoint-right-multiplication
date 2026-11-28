import AK3WeightedExitHNNBinding
import AK3WeightedExitMixed259

namespace AK3.WeightedExit.HNNBinding
open AK3.Class31Orbit (fQuot)
open AK3.RestartExit (project basisRun lastBlock ExcludesEndpoints xY image_E3 image_D3)
open AK3.RestartHistory (Move)
open Multiplicative
open HNNLength
noncomputable section

def enc (a : BrittonSpelling.Segment) : ℤˣ×Base :=
  (if a.1 then 1 else -1,ofAdd a.2)

private theorem rel_of_allowed {a b : BrittonSpelling.Segment}
    (h : BrittonSpelling.allowed a b = true) :
    @chainRel Base _ A4 B3 (enc a) (enc b) := by
  rcases a with ⟨a,i⟩
  rcases b with ⟨b,j⟩
  cases a <;> cases b
  · exact fun _ => rfl
  · have hi : i%3≠0 := by simpa [BrittonSpelling.allowed] using h
    intro hm
    change ofAdd i ∈ HNNExtension.toSubgroup A4 B3 (-1) at hm
    rw [HNNExtension.toSubgroup_neg_one,mem3] at hm
    exact False.elim (hi hm)
  · have hi : i%4≠0 := by simpa [BrittonSpelling.allowed] using h
    intro hm
    change ofAdd i ∈ HNNExtension.toSubgroup A4 B3 1 at hm
    rw [HNNExtension.toSubgroup_one,mem4] at hm
    exact False.elim (hi hm)
  · exact fun _ => rfl

private theorem lift_zip (s t : List BrittonSpelling.Segment) (he : s.length=t.length)
    (h : (s.zip t).all (fun a => BrittonSpelling.allowed a.1 a.2)=true) :
    List.Forall₂ (@chainRel Base _ A4 B3) (s.map enc) (t.map enc) := by
  induction s generalizing t with
  | nil =>
    cases t
    · exact .nil
    · simp at he
  | cons a s ih =>
    cases t with
    | nil => simp at he
    | cons b t =>
      have ht : BrittonSpelling.allowed a b=true ∧
          (s.zip t).all (fun z => BrittonSpelling.allowed z.1 z.2)=true := by
        simpa only [List.zip_cons_cons,List.all_cons,Bool.and_eq_true] using h
      exact .cons (rel_of_allowed ht.1) (ih t (by simpa using he) ht.2)

theorem enc_cyclic (s : List BrittonSpelling.Segment) (h : BrittonSpelling.cyclicOK s=true) :
    @Cyclic Base _ A4 B3 (s.map enc) := by
  cases s with
  | nil => exact ⟨.nil,by simp⟩
  | cons a s =>
    have hzip : ((a::s).zip (s++[a])).all (fun p => BrittonSpelling.allowed p.1 p.2)=true := by
      simpa [BrittonSpelling.cyclicOK] using h
    have g := lift_zip (a::s) (s++[a]) (by simp) hzip
    have ge :
        List.Forall₂ (@chainRel Base _ A4 B3) (enc a::s.map enc) (s.map enc++[enc a]) := by
      simpa only [List.map_cons,List.map_append,List.map_nil] using g
    have chain : ((a::s).map enc ++ [enc a]).IsChain (@chainRel Base _ A4 B3) := by
      exact List.isChain_cons_append_singleton_iff_forall₂.mpr ge
    have split := List.isChain_append.mp chain
    refine ⟨split.1,?_⟩
    intro x hx y hy
    have hy' : enc a=y := by simpa using hy
    subst y
    exact split.2.2 x hx (enc a) rfl

private theorem enc_factor (s : BrittonSpelling.Segment) :
    quotient (BrittonSpelling.factor s)=HNNExtension.t ^ ((enc s).1:ℤ) *
      HNNExtension.of (enc s).2 := by
  rcases s with ⟨a,j⟩
  cases a <;> simp [BrittonSpelling.factor,enc,quotient_x,quotient_y_pow,xx]

theorem enc_word (s : List BrittonSpelling.Segment) :
    quotient (BrittonSpelling.eval s)=word phi (s.map enc) := by
  induction s with
  | nil => simp [BrittonSpelling.eval,word]
  | cons a s ih =>
    have h : BrittonSpelling.eval (a::s)=BrittonSpelling.factor a*BrittonSpelling.eval s := rfl
    rw [h,map_mul,enc_factor,ih]
    rfl

/-- Unconditional bridge for the exact original quotient, using the homomorphism
to an algebraically specified HNN; no injectivity assumption is required. -/
theorem cyclic_length_invariant (s t : List BrittonSpelling.Segment)
    (hs : BrittonSpelling.cyclicOK s=true) (ht : BrittonSpelling.cyclicOK t=true)
    (h : ∃ c : fQuot, BrittonSpelling.eval s=c*BrittonSpelling.eval t*c⁻¹) :
    s.length=t.length := by
  let d : HNNExtension.NormalWord.TransversalPair Base A4 B3 :=
    Classical.choice (HNNExtension.NormalWord.TransversalPair.nonempty Base A4 B3)
  obtain ⟨c,hc⟩ := h
  have mapped := congrArg quotient hc
  simp only [quotient.map_mul,quotient.map_inv,enc_word] at mapped
  have q := conjugate_cyclic_length phi d (s.map enc) (t.map enc)
    (enc_cyclic _ hs) (enc_cyclic _ ht) (quotient c) mapped
  simpa only [List.length_map] using q

theorem mixed_all_xy (j : ℤ) (a b : Verify.F) (ns : List Move) (k : ℤ) :
    project (basisRun ns (lastBlock (mixedPrefix j) a b))≠(1,xY k) :=
  mixed_all_of_cyclic_length cyclic_length_invariant j a b ns k

theorem mixed_all_E3_D3 (j : ℤ) (a b : Verify.F) (ns : List Move) :
    ExcludesEndpoints (project (basisRun ns (lastBlock (mixedPrefix j) a b))) := by
  unfold ExcludesEndpoints
  rw [image_E3,image_D3]
  exact ⟨mixed_all_xy j a b ns 1,mixed_all_xy j a b ns (-3)⟩

theorem mixed_j259_control (a b : Verify.F) (ns : List Move) :
    ExcludesEndpoints (project (basisRun ns (lastBlock (mixedPrefix 259) a b))) :=
  mixed_all_E3_D3 259 a b ns

end
open Lean in
run_cmd do
  for d in [``enc_cyclic,``enc_word,``cyclic_length_invariant,``mixed_all_xy,
      ``mixed_all_E3_D3,``mixed_j259_control] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.WeightedExit.HNNBinding
