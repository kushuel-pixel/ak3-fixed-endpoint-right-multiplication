import AK3RestartExitCyclic

namespace AK3.RestartExit
open Verify.AtomicSemantics
open AK3.Class31Orbit (fQuot fPi fx fy)
open AK3.Class31Entry (f)
open AK3.RestartBands (baseL U r5)
open AK3.RestartHistory
noncomputable section

theorem project_basis_step (m : AK3.RestartHistory.Move) (p : GroupState) :
    project (basisStep m p)=basisStep m (project p) := by
  cases m <;> simp only [project,basisStep,map_mul,map_inv]

theorem project_basis_run (ns : List AK3.RestartHistory.Move) (p : GroupState) :
    project (basisRun ns p)=basisRun ns (project p) := by
  induction ns generalizing p with
  | nil => rfl
  | cons m t ih =>
    change project (basisRun t (basisStep m p))=basisRun t (basisStep m (project p))
    rw [ih,project_basis_step]

theorem project_block (p : GroupState) (a b : Verify.F) :
    project (lastBlock p a b)=lastBlock (project p) (fPi a) (fPi b) := by
  simp only [project,lastBlock,map_mul,map_inv]

def ExcludesEndpoints (p : fQuot × fQuot) : Prop :=
  p ≠ project (evalState AK3.Class31Route.E3) ∧ p ≠ project (evalState D3)

/-- The final block may use arbitrary F conjugators. Only the history before it is assumed proper. -/
theorem before_last_E3_D3 (J : Subgroup fQuot) (hL : baseL≤J) (hp : J≠⊤)
    (r s : Frame) (hist : History J r s) (hu : fPi r.u=1) (hv : fPi r.v∈baseL)
    (hx : (expPair r.v).1=1) (a b : Verify.F) (ns : List AK3.RestartHistory.Move) :
    ExcludesEndpoints (project (basisRun ns (lastBlock (actual s) a b))) := by
  unfold ExcludesEndpoints
  rw [project_basis_run,project_block,image_E3,image_D3]
  exact ⟨cyclic_before_last_no J hL hp r s hist hu hv hx (fPi a) (fPi b) ns 1,
    cyclic_before_last_no J hL hp r s hist hu hv hx (fPi a) (fPi b) ns (-3)⟩

def startingS : Frame :=
  ⟨Verify.x⁻¹,Verify.x*f*Verify.x⁻¹,Verify.x*(evalState AK3.Class31Route.S).2*Verify.x⁻¹⟩

theorem startingS_actual : actual startingS=evalState AK3.Class31Route.S := by
  have ef : (evalState AK3.Class31Route.S).1=f := rfl
  apply Prod.ext
  · rw [ef]
    simp only [startingS,actual]
    group
  · simp only [startingS,actual]
    group

theorem startingS_killed : fPi startingS.u=1 := by
  have hf : fPi f=1 := (QuotientGroup.eq_one_iff f).2
    (Subgroup.subset_normalClosure (Set.mem_singleton f))
  simp only [startingS,map_mul,map_inv,hf,mul_one,mul_inv_cancel]

theorem startingS_seed : fPi startingS.v=U := by
  have eq : (evalState AK3.Class31Route.S).2 =
      Verify.x^(2:ℤ)*Verify.y^(-5:ℤ)*Verify.x⁻¹*Verify.y^(5:ℤ) := by decide +kernel
  change fPi (Verify.x*(evalState AK3.Class31Route.S).2*Verify.x⁻¹)=U
  rw [eq]
  simp only [map_mul,map_zpow,map_inv,U,r5,fx,fy]

theorem startingS_height : (expPair startingS.v).1=1 := by
  change (expPair (Verify.x*(evalState AK3.Class31Route.S).2*Verify.x⁻¹)).1=1
  rw [exp_conj]
  change AK3.Class31Height.exponent 0 (evalState AK3.Class31Route.S).2=1
  unfold AK3.Class31Height.exponent evalState
  rw [FreeGroup.lift_mk]
  rfl

/-- Exact S in the L gauge (t₀=x⁻¹), and only histories staying within the indicated J
before their last conjugation. Not an unconditional no-path result. -/
theorem S_before_last_E3_D3 (J : Subgroup fQuot) (hL : baseL≤J) (hp : J≠⊤)
    (s : Frame) (hist : History J startingS s) (a b : Verify.F) (ns : List AK3.RestartHistory.Move) :
    ExcludesEndpoints (project (basisRun ns (lastBlock (actual s) a b))) := by
  have hseed : fPi startingS.v∈baseL := by
    rw [startingS_seed]
    exact Subgroup.subset_closure (by simp)
  exact before_last_E3_D3 J hL hp startingS s hist startingS_killed hseed startingS_height a b ns

end
open Lean in
run_cmd do
 for d in [``project_basis_run,``project_block,``before_last_E3_D3,
     ``startingS_actual,``startingS_killed,``startingS_seed,``startingS_height,``S_before_last_E3_D3] do
  let used ← Lean.collectAxioms d
  unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
    throwError m!"Unexpected axioms: {used}"
end AK3.RestartExit
