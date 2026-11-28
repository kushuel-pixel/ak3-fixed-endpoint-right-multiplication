import AK3RestartKnownBlock

namespace AK3.RestartObserved
open Verify.AtomicSemantics Verify.ReducedWords
open AK3.Class31Orbit (fQuot fPi fx fy f_relation)
open AK3.Class31Entry (f)
open AK3.RestartBands AK3.RestartCoset AK3.RestartHistory
open AK3.RestartPorts (source_target_shift)
open AK3.RestartKnownBlock
noncomputable section

def shiftedFrame (h p q : Verify.F) : Frame :=
  ⟨h⁻¹,h*p*h⁻¹,h*q*h⁻¹⟩

theorem shiftedFrame_actual (h p q : Verify.F) : actual (shiftedFrame h p q) = (p,q) := by
  apply Prod.ext <;> simp only [actual,shiftedFrame] <;> group

theorem shiftedFrame_det (h p q : Verify.F) :
    determinant (expPair (shiftedFrame h p q).u) (expPair (shiftedFrame h p q).v) =
    determinant (expPair p) (expPair q) := by
  simp only [shiftedFrame,exp_conj]

theorem shiftedFrame_first_mem (h : Verify.F) : fPi (shiftedFrame h f 1).u ∈ baseL := by
  have hf : fPi f = 1 := (QuotientGroup.eq_one_iff f).2
    (Subgroup.subset_normalClosure (Set.mem_singleton f))
  simp only [shiftedFrame,map_mul,map_inv,hf,mul_one,mul_inv_cancel]
  exact baseL.one_mem

def pt (v : fQuot) (a : ℤ) : Cos baseL := coset baseL (v*fy^a)

theorem slide (v : fQuot) (a b : ℤ) :
    rightMove baseL (fy^b) (pt v a) = pt v (a+b) := by
  simp only [pt,rightMove_mk,mul_assoc,zpow_add]

theorem hop (v : fQuot) (a b c : ℤ) (h : a+b=c) :
    rightMove baseL (fy^b) (pt v a) = pt v c := (slide v a b).trans (congrArg (pt v) h)

theorem advance {v w : fQuot} {a b : ℤ}
    (h : rightMove baseL fx (pt v a) = pt w b) (k : ℤ) :
    rightMove baseL fx (pt v (a+3*k)) = pt w (b+4*k) := by
  rw [← slide,← slide,source_target_shift,h]

theorem retreat {c d : Cos baseL} (h : rightMove baseL fx c=d) :
    rightMove baseL fx⁻¹ d=c := by
  rw [← h,← rightMove_mul,mul_inv_cancel,rightMove_one]

theorem pt_base : pt gA 3 = coset baseL 1 := by
  unfold pt gA
  have e : fy^(-3:ℤ)*fy^(3:ℤ)=1 := by group
  rw [e]

def h39 : Verify.F := Verify.x*Verify.y
def q39 : Verify.F := FreeGroup.mk row39.2
def frame39 : Frame := shiftedFrame h39 f q39

theorem row39_actual : actual frame39 = evalState row39 := by
  rw [frame39,shiftedFrame_actual]
  have hf : (evalState row39).1=f := by
    rw [AK3.Class31Shear.f_word]
    decide +kernel
  exact Prod.ext hf.symm rfl

private theorem quotient39 :
    fPi (h39*q39*h39⁻¹) =
      fx*fy^(4:ℤ)*fx⁻¹*fy^(2:ℤ)*fx*fy^(-4:ℤ)*fx*fy^(-1:ℤ)*fx⁻¹ := by
  have e : h39*q39*h39⁻¹ =
      Verify.x*Verify.y^(4:ℤ)*Verify.x⁻¹*Verify.y^(2:ℤ)*Verify.x*
        Verify.y^(-4:ℤ)*Verify.x*Verify.y^(-1:ℤ)*Verify.x⁻¹ := by decide +kernel
  rw [e]
  simp only [map_mul,map_inv,map_zpow,fx,fy]

theorem row39_loop :
    rightMove baseL (fPi (h39*q39*h39⁻¹)) (coset baseL 1) = coset baseL 1 := by
  rw [quotient39,← pt_base]
  have band := all_endpoints baseL le_rfl
  have h₀ : rightMove baseL fx (pt gA 3)=pt gB 0 := advance band.1 1
  have h₁ : rightMove baseL fx⁻¹ (pt gB 4)=pt gA 6 := retreat (advance band.1 2)
  have h₂ : rightMove baseL fx (pt gA 8)=pt gE 4 := advance band.2.2.2.2.1 2
  have h₃ : rightMove baseL fx (pt gE 0)=pt gB 1 := band.2.2.2.2.2.1
  have h₄ : rightMove baseL fx⁻¹ (pt gB 0)=pt gA 3 := retreat h₀
  rw [rightMove_mul,rightMove_mul,rightMove_mul,rightMove_mul,rightMove_mul,rightMove_mul,rightMove_mul,rightMove_mul]
  rw [h₀,hop gB 0 4 4 (by decide),h₁,hop gA 6 2 8 (by decide),h₂,hop gE 4 (-4) 0 (by decide),h₃,hop gB 1 (-1) 0 (by decide),h₄]

theorem row39_second_mem : fPi frame39.v ∈ baseL :=
  (rightPerm_base_iff baseL _).1 row39_loop

theorem row39_first_mem : fPi frame39.u ∈ baseL :=
  shiftedFrame_first_mem h39

private theorem f_exp : expPair f = (0,-1) := by
  apply Prod.ext <;> unfold expPair f evalState AK3.Class31Height.exponent <;>
    rw [FreeGroup.lift_mk] <;> rfl

theorem row39_columns : expPair frame39.u = (0,-1) ∧ expPair frame39.v = (1,1) := by
  refine ⟨(exp_conj _ _).trans f_exp, (exp_conj _ _).trans ?_⟩
  apply Prod.ext <;> unfold expPair q39 AK3.Class31Height.exponent <;>
    rw [FreeGroup.lift_mk] <;> rfl

theorem row39_det : determinant (expPair frame39.u) (expPair frame39.v) = 1 := by
  rw [row39_columns.1,row39_columns.2]
  decide +kernel

theorem exact39_frame :
    groupRun (AK3.RestartStep13.prefix13 ++ nielsen14to26 ++ conjugate27to37 ++ then38to39)
      (evalState AK3.Class31Route.S) = actual frame39 :=
  exact_prefix39.trans row39_actual.symm

end
open Lean in
run_cmd do
 for d in [``shiftedFrame_actual,``exact39_frame,``row39_loop,``row39_columns,``row39_det,
     ``row39_first_mem,``row39_second_mem] do
  let used ← Lean.collectAxioms d
  unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
    throwError m!"Unexpected axioms: {used}"
end AK3.RestartObserved
