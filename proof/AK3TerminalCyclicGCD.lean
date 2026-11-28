import AK3TerminalCyclicUnified

namespace AK3.Terminal.Cyclic
open AK3.Class31Orbit (fQuot)
open AK3.LeadingN (height height_conj)
open AK3.RestartExit (degree xY project basisRun basisStep lastBlock project_basis_run project_block)
open AK3.RawCN (COnly NOnly n_run c_run)
open AK3.Class31Route (S)
open AK3.WeightedExit (r start_left_trivial)
open Verify.AtomicSemantics (Move GroupState WordState groupRun groupStep wordRun evalState eval_wordRun moveId)
noncomputable section

def Divides (d : ℤ) (p : fQuot×fQuot) : Prop :=
  d∣height degree p.1 ∧ d∣height degree p.2

private theorem left_add (d a b : ℤ) : (d∣a+b) ∧ (d∣b) ↔ (d∣a) ∧ (d∣b) := by
  constructor
  · rintro ⟨h,k⟩
    exact ⟨by simpa using dvd_sub h k,k⟩
  · rintro ⟨h,k⟩
    exact ⟨dvd_add h k,k⟩

private theorem right_add (d a b : ℤ) : (d∣a) ∧ (d∣b+a) ↔ (d∣a) ∧ (d∣b) := by
  simpa only [and_comm] using left_add d b a

private theorem left_sub (d a b : ℤ) : (d∣a-b) ∧ (d∣b) ↔ (d∣a) ∧ (d∣b) := by
  constructor
  · rintro ⟨h,k⟩
    exact ⟨by simpa using dvd_add h k,k⟩
  · rintro ⟨h,k⟩
    exact ⟨dvd_sub h k,k⟩

private theorem right_sub (d a b : ℤ) : (d∣a) ∧ (d∣b-a) ↔ (d∣a) ∧ (d∣b) := by
  simpa only [and_comm] using left_sub d b a

private theorem step_divisor (d : ℤ) (p : fQuot×fQuot) (m : AK3.RestartHistory.Move) :
    Divides d (basisStep m p) ↔ Divides d p := by
  cases m
  · simp [Divides,basisStep,ht_inv]
  · simp [Divides,basisStep,ht_inv]
  · exact by simpa only [Divides,basisStep,ht_mul] using left_add d (height degree p.1) (height degree p.2)
  · exact by simpa only [Divides,basisStep,ht_mul] using right_add d (height degree p.1) (height degree p.2)
  · exact by simpa only [Divides,basisStep,ht_mul,ht_inv,sub_eq_add_neg] using left_sub d (height degree p.1) (height degree p.2)
  · exact by simpa only [Divides,basisStep,ht_mul,ht_inv,sub_eq_add_neg] using right_sub d (height degree p.1) (height degree p.2)
  · exact and_comm

private theorem basis_divisor (d : ℤ) (p : fQuot×fQuot) (ns : List AK3.RestartHistory.Move) :
    Divides d (basisRun ns p) ↔ Divides d p := by
  induction ns generalizing p with
  | nil => rfl
  | cons m ns ih =>
    change Divides d (basisRun ns (basisStep m p)) ↔ Divides d p
    rw [ih,step_divisor]

private theorem conjugation_divisor (d : ℤ) (p : fQuot×fQuot) (a b : fQuot) :
    Divides d (lastBlock p a b) ↔ Divides d p := by
  simp only [Divides,lastBlock,height_conj]

theorem raw_step_divisor (d : ℤ) (p : GroupState) (m : Move) :
    Divides d (project (groupStep m p)) ↔ Divides d (project p) := by
  change Divides d (project (groupRun [m] p)) ↔ Divides d (project p)
  by_cases h : moveId m<6
  · have hn : NOnly [m] := by simpa [NOnly] using h
    rw [n_run [m] hn,project_basis_run,basis_divisor]
  · have hc : COnly [m] := by simpa [COnly] using Nat.le_of_not_gt h
    rw [c_run [m] hc,project_block,conjugation_divisor]

theorem raw_divisor (d : ℤ) (p : GroupState) (ms : List Move) :
    Divides d (project (groupRun ms p)) ↔ Divides d (project p) := by
  induction ms generalizing p with
  | nil => rfl
  | cons m ms ih =>
    change Divides d (project (groupRun ms (groupStep m p))) ↔ Divides d (project p)
    rw [ih,raw_step_divisor]

def rowGCD (p : fQuot×fQuot) : ℕ :=
  (height degree p.1).natAbs.gcd (height degree p.2).natAbs

private theorem gcd_profile (p : fQuot×fQuot) (d : ℕ) : d∣rowGCD p ↔ Divides (d:ℤ) p := by
  rw [rowGCD,Nat.dvd_gcd_iff]
  simp only [Divides,Int.natCast_dvd]

theorem gcd_original_raw (p : GroupState) (ms : List Move) :
    rowGCD (project (groupRun ms p))=rowGCD (project p) := by
  have h (d : ℕ) : d∣rowGCD (project (groupRun ms p)) ↔ d∣rowGCD (project p) := by
    rw [gcd_profile,gcd_profile,raw_divisor]
  exact Nat.dvd_antisymm ((h _).mp (dvd_refl _)) ((h _).mpr (dvd_refl _))

theorem gcd_from_S (pre : List Move) : CoprimeRows degree (project (evalState (wordRun pre S))) := by
  change rowGCD (project (evalState (wordRun pre S)))=1
  rw [eval_wordRun,gcd_original_raw]
  have start : project (evalState S)=(1,r) := Prod.ext start_left_trivial rfl
  rw [start]
  change (height degree 1).natAbs.gcd (height degree r).natAbs=1
  rw [AK3.RawCN.r_height]
  simp [height]

theorem raw_after_S_exact (pre : List Move) (k : ℤ)
    (a : Exhibit (project (evalState (wordRun pre S))).1)
    (b : Exhibit (project (evalState (wordRun pre S))).2) :
    (∃ cs ns : List Move, COnly cs ∧ NOnly ns ∧
      project (evalState (wordRun (cs++ns) (wordRun pre S)))=(1,xY k)) ↔ Passes a ∧ Passes b := by
  rw [raw_two_row_exact,show CoprimeRows degree (project (evalState (wordRun pre S))) ↔ True from
    iff_true_intro (gcd_from_S pre),true_and]

end
open Lean in
run_cmd do
  for d in [``raw_step_divisor,``raw_divisor,``gcd_original_raw,``gcd_from_S,``raw_after_S_exact] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"

end AK3.Terminal.Cyclic
