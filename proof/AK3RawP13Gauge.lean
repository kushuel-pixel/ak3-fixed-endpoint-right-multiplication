import AK3RestartStep13
import AK3YBoundaryThreeRoutes

namespace AK3.P13
open AK3.Class31Orbit (fQuot fPi fx fy)
open AK3.RestartStep13 (restartPair prefix13 prefix13_word)
open AK3.RestartExit (project basisRun basisStep lastBlock)
open AK3.LeadingN (leadingMiddle)
open AK3.WeightedExit (r r_word)
open Verify.AtomicSemantics (evalState wordRun)

noncomputable def seedGauge : fQuot := fy^(2:ℤ)

theorem project_restartPair :
    project (evalState restartPair)=(1,seedGauge*r*seedGauge⁻¹) := by
  have p : (evalState restartPair).1 =
      Verify.y^(3:ℤ)*Verify.x*Verify.y^(-4:ℤ)*Verify.x⁻¹ := by decide +kernel
  have q : (evalState restartPair).2 =
      Verify.y^(2:ℤ)*Verify.x*Verify.x*Verify.y⁻¹*Verify.x⁻¹ := by decide +kernel
  have pinch : fx⁻¹*fy^(-3:ℤ)*fx=fy^(-4:ℤ) := by
    simpa using AK3.RestartFreeY.pinch (-1)
  apply Prod.ext
  · change fPi (evalState restartPair).1=1
    rw [p,map_mul,map_mul,map_mul,map_inv,map_zpow,map_zpow]
    change fy^(3:ℤ)*fx*fy^(-4:ℤ)*fx⁻¹=1
    rw [←pinch]
    group
  · change fPi (evalState restartPair).2=seedGauge*r*seedGauge⁻¹
    rw [q,map_mul,map_mul,map_mul,map_mul,map_inv,map_inv,map_zpow,r_word]
    change fy^(2:ℤ)*fx*fx*fy⁻¹*fx⁻¹=fy^(2:ℤ)*(fx*fx*fy^(-5:ℤ)*fx⁻¹*fy^(5:ℤ))*(fy^(2:ℤ))⁻¹
    have h : fy^(-5:ℤ)=fy⁻¹*fy^(-4:ℤ) := by
      rw [←zpow_neg_one,←zpow_add]; rfl
    rw [h,←pinch,←zpow_neg]
    group

theorem project_observed_prefix :
    project (evalState (wordRun prefix13 AK3.Class31Route.S))=(1,seedGauge*r*seedGauge⁻¹) := by
  rw [prefix13_word,project_restartPair]

def bothConj {G : Type*} [Group G] (g : G) (p : G×G) : G×G :=
  (g*p.1*g⁻¹,g*p.2*g⁻¹)

theorem basis_seed_covariance {G : Type*} [Group G] (g : G)
    (ns : List AK3.RestartHistory.Move) (p : G×G) :
    basisRun ns (bothConj g p)=bothConj g (basisRun ns p) := by
  induction ns generalizing p with
  | nil => rfl
  | cons m ns ih =>
    change basisRun ns (basisStep m (bothConj g p))=bothConj g (basisRun ns (basisStep m p))
    rw [←ih]
    congr 1
    cases m <;> apply Prod.ext <;> simp only [basisStep,bothConj] <;> group

theorem leadingMiddle_seed_conj {G : Type*} [Group G] (s g a b : G)
    (ns ms : List AK3.RestartHistory.Move) :
    leadingMiddle (g*s*g⁻¹) a b ns ms = leadingMiddle s (a*g) (b*g) ns ms := by
  have eq : ((1:G),g*s*g⁻¹)=bothConj g (1,s) := by simp [bothConj]
  unfold leadingMiddle
  rw [eq,basis_seed_covariance]
  congr 1
  apply Prod.ext <;> simp only [lastBlock,bothConj] <;> group

open Lean in
run_cmd do
  for d in [``project_restartPair,``project_observed_prefix,``basis_seed_covariance,``leadingMiddle_seed_conj] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"

end AK3.P13
