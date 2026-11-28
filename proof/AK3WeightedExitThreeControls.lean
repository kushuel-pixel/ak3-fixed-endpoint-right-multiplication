import AK3WeightedExitThree

namespace AK3.WeightedExit
open AK3.Class31Orbit (fQuot fPi)
open AK3.RestartHistory (Move expPair)
open AK3.RestartExit (project basisRun basisStep lastBlock ExcludesEndpoints project_basis_run
  project_block degree degree_word)
open Verify.AtomicSemantics (GroupState evalState)
noncomputable section

inductive SignedNielsen : List Move → Prop
  | nil : SignedNielsen []
  | left {xs} : SignedNielsen xs → SignedNielsen (.leftInv::xs)
  | right {xs} : SignedNielsen xs → SignedNielsen (.rightInv::xs)
  | swap {xs} : SignedNielsen xs → SignedNielsen (.swap::xs)

private theorem some_fix_inv {a : fQuot} (h : ∃ p, Fixes a p) : ∃ p, Fixes a⁻¹ p := by
  obtain ⟨p,hp⟩ := h
  refine ⟨p,?_⟩
  unfold Fixes at *
  conv_lhs => rw [←hp]
  rw [map_inv,run_inv_cancel]

theorem signed_basis_keeps {ns : List Move} (h : SignedNielsen ns) (p : fQuot×fQuot)
    (hp : RowHasFixes p) : RowHasFixes (basisRun ns p) := by
  induction h generalizing p with
  | nil => exact hp
  | left _ ih => exact ih (basisStep .leftInv p) ⟨some_fix_inv hp.1,hp.2⟩
  | right _ ih => exact ih (basisStep .rightInv p) ⟨hp.1,some_fix_inv hp.2⟩
  | swap _ ih => exact ih (basisStep .swap p) ⟨hp.2,hp.1⟩

theorem three_blocks_signed_second_gap (a b c d e f : Verify.F)
    (ms ns tail : List Move) (h : SignedNielsen ns) :
    ExcludesEndpoints (project (basisRun tail
      (lastBlock (basisRun ns (secondBlock a b c d ms)) e f))) := by
  apply separate_before_last_E3_D3
  rw [project_basis_run]
  exact signed_basis_keeps h _ (second_block_both_fix a b c d ms)

private theorem seed_first : (project (evalState AK3.Class31Route.S)).1=1 :=
  start_left_trivial

private theorem seed_second : (project (evalState AK3.Class31Route.S)).2≠1 := by
  intro h
  change fPi (evalState AK3.Class31Route.S).2=1 at h
  have eh := degree_word (evalState AK3.Class31Route.S).2
  rw [h,map_one] at eh
  have data : (expPair (evalState AK3.Class31Route.S).2).1=1 := by decide +kernel
  rw [data] at eh
  exact (by decide : (1 : Multiplicative ℤ).toAdd ≠ 1) eh

theorem empty_first_gap_trivial (a b : Verify.F) :
    (project (firstGap a b [])).1=1 := by
  change (project (lastBlock (evalState AK3.Class31Route.S) a b)).1=1
  rw [project_block]
  change fPi a*(project (evalState AK3.Class31Route.S)).1*(fPi a)⁻¹=1
  rw [seed_first,mul_one,mul_inv_cancel]

/-- Nontrivial control: one multiplication in the first gap makes BOTH
quotient rows nonidentity, irrespective of the first conjugators. The
signed-gap rule, not the trivial-first-row rule, applies to this fixture. -/
theorem single_multiply_first_gap_nontrivial (a b : Verify.F) :
    (project (firstGap a b [.leftRight])).1≠1 ∧
    (project (firstGap a b [.leftRight])).2≠1 := by
  unfold firstGap
  rw [project_basis_run,project_block]
  let r := (project (evalState AK3.Class31Route.S)).2
  let t := fPi b*r*(fPi b)⁻¹
  have ne : t≠1 := by
    intro ht
    apply seed_second
    change r=1
    calc
      r=(fPi b)⁻¹*t*(fPi b) := by unfold t; group
      _=1 := by rw [ht,mul_one,inv_mul_cancel]
  have zero : fPi a*(project (evalState AK3.Class31Route.S)).1*(fPi a)⁻¹=1 := by
    rw [seed_first,mul_one,mul_inv_cancel]
  change (fPi a*(project (evalState AK3.Class31Route.S)).1*(fPi a)⁻¹)*t≠1 ∧ t≠1
  rw [zero,one_mul]
  exact ⟨ne,ne⟩

theorem concrete_nontrivial_first_gap (a b c d e f : Verify.F) (tail : List Move) :
    ExcludesEndpoints (project (basisRun tail
      (lastBlock (basisRun [.leftInv,.swap,.rightInv] (secondBlock a b c d [.leftRight])) e f))) :=
  three_blocks_signed_second_gap a b c d e f _ _ tail
    (.left (.swap (.right .nil)))

end
open Lean in
run_cmd do
  for d in [``signed_basis_keeps,``three_blocks_signed_second_gap,``empty_first_gap_trivial,
      ``single_multiply_first_gap_nontrivial,``concrete_nontrivial_first_gap] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.WeightedExit
