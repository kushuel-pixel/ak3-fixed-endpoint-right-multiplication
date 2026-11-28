import AK3WeightedExitAction

namespace AK3.WeightedExit
open AK3.Class31Orbit (fQuot fNormal fPi fx fy)
open AK3.RestartHistory
open Verify.AtomicSemantics MulOpposite
noncomputable section

def shiftLabel (p : State) (z : ℤ) : State := (p.1,p.2+z)
private def Translation (g : Action) : Prop :=
  ∀ p z, run g (shiftLabel p z)=shiftLabel (run g p) z

private theorem translate_mul {g h : Action} (hg : Translation g) (hh : Translation h) :
    Translation (g*h) := by
  intro p z
  rw [run_mul,run_mul,hg,hh]

private theorem translate_inv {g : Action} (hg : Translation g) : Translation g⁻¹ := by
  intro p z
  have e := hg (run g⁻¹ p) z
  have back : run g (run g⁻¹ p)=p := by
    rw [←run_mul,inv_mul_cancel,run_one]
  rw [back] at e
  apply (unop g).injective
  change run g (run g⁻¹ (shiftLabel p z))=run g (shiftLabel (run g⁻¹ p) z)
  rw [←run_mul,inv_mul_cancel,run_one,e]

private theorem translate_free (w : Verify.F) : Translation (freeAction w) := by
  refine FreeGroup.induction_on w ?_ ?_ ?_ ?_
  · intro p z
    rw [map_one,run_one,run_one]
  · intro i p z
    fin_cases i
    · change run (freeAction Verify.x) (shiftLabel p z)=shiftLabel (run (freeAction Verify.x) p) z
      rw [free_x]
      apply Prod.ext
      · rfl
      · change (p.2+z)+weight p.1=(p.2+weight p.1)+z
        omega
    · change run (freeAction Verify.y) (shiftLabel p z)=shiftLabel (run (freeAction Verify.y) p) z
      rw [free_y]
      rfl
  · intro _ h
    rw [map_inv]
    exact translate_inv h
  · intro _ _ h h'
    rw [map_mul]
    exact translate_mul h h'

theorem translates_labels (g : fQuot) (p : State) (z : ℤ) :
    run (quotientAction g) (shiftLabel p z)=shiftLabel (run (quotientAction g) p) z := by
  obtain ⟨w,rfl⟩ := QuotientGroup.mk'_surjective fNormal g
  change run (quotientAction (fPi w)) (shiftLabel p z)=shiftLabel (run (quotientAction (fPi w)) p) z
  rw [lift_exact]
  exact translate_free w p z

private theorem fiber_formula (g : fQuot) (z : ℤ) :
    run (quotientAction g) (base,z)=shiftLabel (run (quotientAction g) base0) z := by
  have e : shiftLabel base0 z=(base,z) := by simp [shiftLabel,base0]
  rw [←e,translates_labels]

/-- Earlier differences may be any quotient element preserving the underlying base point. -/
def baseStabilizer : Subgroup fQuot where
  carrier := {g | (run (quotientAction g) base0).1=base}
  one_mem' := by
    change (run (quotientAction 1) base0).1=base
    rw [map_one,run_one]
    rfl
  mul_mem' := by
    intro a b ha hb
    change (run (quotientAction a) base0).1=base at ha
    change (run (quotientAction b) base0).1=base at hb
    change (run (quotientAction (a*b)) base0).1=base
    have e : run (quotientAction a) base0=(base,(run (quotientAction a) base0).2) := Prod.ext ha rfl
    rw [map_mul,run_mul,e,fiber_formula]
    exact hb
  inv_mem' := by
    intro a ha
    change (run (quotientAction a) base0).1=base at ha
    change (run (quotientAction a⁻¹) base0).1=base
    let j := (run (quotientAction a) base0).2
    have e : run (quotientAction a) (base,-j)=base0 := by
      rw [fiber_formula]
      apply Prod.ext
      · exact ha
      · change j + -j=0
        omega
    rw [←e,map_inv,run_inv_cancel]

def labelKernel : Subgroup fQuot where
  carrier := {g | run (quotientAction g) base0=base0}
  one_mem' := by change run (quotientAction 1) base0=base0; rw [map_one,run_one]
  mul_mem' := by
    intro a b ha hb
    change run (quotientAction a) base0=base0 at ha
    change run (quotientAction b) base0=base0 at hb
    change run (quotientAction (a*b)) base0=base0
    rw [map_mul,run_mul,ha,hb]
  inv_mem' := by
    intro a ha
    change run (quotientAction a) base0=base0 at ha
    change run (quotientAction a⁻¹) base0=base0
    conv_lhs => rw [←ha]
    rw [map_inv,run_inv_cancel]

theorem x_in_stabilizer : fx∈baseStabilizer := by
  change (run (quotientAction fx) base0).1=base
  rw [x_step]

theorem y_not_stabilizer : fy∉baseStabilizer := by
  change (run (quotientAction fy) base0).1≠base
  rw [y_step]
  decide +kernel

theorem x_powers_in_stabilizer (m : ℤ) : fx^m ∈ baseStabilizer :=
  baseStabilizer.zpow_mem x_in_stabilizer m

private theorem fixing_entire_fiber {a : fQuot} (ha : a∈labelKernel) (z : ℤ) :
    run (quotientAction a) (base,z)=(base,z) := by
  change run (quotientAction a) base0=base0 at ha
  rw [fiber_formula,ha]
  simp [shiftLabel,base0]

theorem kernel_conj {b a : fQuot} (hb : b∈baseStabilizer) (ha : a∈labelKernel) :
    b*a*b⁻¹∈labelKernel := by
  change run (quotientAction (b*a*b⁻¹)) base0=base0
  have i : (run (quotientAction b) base0).1=base := hb
  have e : run (quotientAction b) base0=(base,(run (quotientAction b) base0).2) := Prod.ext i rfl
  rw [map_mul,map_mul,map_inv,run_mul,run_mul]
  rw [show run (quotientAction a) (run (quotientAction b) base0)=run (quotientAction b) base0 from by
    rw [e,fixing_entire_fiber ha]]
  exact run_inv_cancel _ _

def startingS : Frame := ⟨1,(evalState AK3.Class31Route.S).1,(evalState AK3.Class31Route.S).2⟩

theorem startingS_actual : actual startingS=evalState AK3.Class31Route.S := by
  simp [startingS,actual]

def RowsFix (r : Frame) : Prop := fPi r.u∈labelKernel ∧ fPi r.v∈labelKernel

theorem startingS_fixed : RowsFix startingS := by
  change run (quotientAction (fPi (evalState AK3.Class31Route.S).1)) base0=base0 ∧
    run (quotientAction (fPi (evalState AK3.Class31Route.S).2)) base0=base0
  rw [lift_exact,lift_exact]
  exact seeds_fix

private theorem nielsen_keeps {r : Frame} (m : AK3.RestartHistory.Move) (h : RowsFix r) :
    RowsFix (nielsen r m) := by
  obtain ⟨a,b⟩ := h
  cases m <;> simp only [RowsFix,nielsen,map_mul,map_inv]
  · exact ⟨labelKernel.inv_mem a,b⟩
  · exact ⟨a,labelKernel.inv_mem b⟩
  · exact ⟨labelKernel.mul_mem a b,b⟩
  · exact ⟨a,labelKernel.mul_mem b a⟩
  · exact ⟨labelKernel.mul_mem a (labelKernel.inv_mem b),b⟩
  · exact ⟨a,labelKernel.mul_mem b (labelKernel.inv_mem a)⟩
  · exact ⟨b,a⟩

theorem keeps_invariant {r s : Frame} (h : History baseStabilizer r s) (h₀ : RowsFix r) : RowsFix s := by
  induction h with
  | nil => exact h₀
  | snoc h p ih =>
    cases p with
    | nl m => exact nielsen_keeps m ih
    | cc _ _ hd =>
      refine ⟨ih.1,?_⟩
      simp only [reframe,map_mul,map_inv]
      exact kernel_conj hd ih.2

end
open Lean in
run_cmd do
 for d in [``translates_labels,``kernel_conj,``startingS_actual,``startingS_fixed,
    ``x_powers_in_stabilizer,``y_not_stabilizer,``keeps_invariant] do
  let used ← Lean.collectAxioms d
  unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
    throwError m!"Unexpected axioms: {used}"
end AK3.WeightedExit
