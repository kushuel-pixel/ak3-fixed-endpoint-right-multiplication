import AK3WeightedExitHNNClose

namespace AK3.RawCN
open Verify.AtomicSemantics (Move moveId groupStep groupRun GroupState)
open AK3.RestartExit (basisStep basisRun lastBlock)
noncomputable section

abbrev Basis := AK3.RestartHistory.Move

def NOnly (ms : List Move) : Prop := ∀ m ∈ ms, moveId m < 6
def COnly (ms : List Move) : Prop := ∀ m ∈ ms, 6 ≤ moveId m

def toBasis : Move → Option Basis
  | .m0 => some .leftInv
  | .m1 => some .rightInv
  | .m2 => some .leftRight
  | .m3 => some .leftDiv
  | .m4 => some .rightLeft
  | .m5 => some .rightDiv
  | _ => none

def basisOf (ms : List Move) : List Basis := ms.filterMap toBasis

private theorem n_step (m : Move) (h : moveId m<6) (p : GroupState) :
    ∃ b, toBasis m=some b ∧ groupStep m p=basisStep b p := by
  rcases p with ⟨a,b⟩
  cases m <;> first | exact ⟨_,rfl,rfl⟩ | simp [moveId] at h

theorem n_run (ms : List Move) (hn : NOnly ms) (p : GroupState) :
    groupRun ms p=basisRun (basisOf ms) p := by
  induction ms generalizing p with
  | nil => rfl
  | cons a t ih =>
    obtain ⟨b,bt,bs⟩ := n_step a (hn a (List.mem_cons_self ..)) p
    unfold basisOf
    simp only [groupRun,List.filterMap_cons,bt,basisRun]
    rw [bs]
    exact ih (fun m hm => hn m (List.mem_cons_of_mem a hm)) _

theorem n_length (ms : List Move) (hn : NOnly ms) : (basisOf ms).length=ms.length := by
  induction ms with
  | nil => rfl
  | cons a t ih =>
    obtain ⟨b,bt,_⟩ := n_step a (hn a (List.mem_cons_self ..)) (1,1)
    unfold basisOf
    simp only [List.filterMap_cons,bt,List.length_cons]
    exact congrArg Nat.succ (ih (fun m hm => hn m (List.mem_cons_of_mem a hm)))

theorem swap_not_in_basis (ms : List Move) : .swap ∉ basisOf ms := by
  intro h
  obtain ⟨m,_,hm⟩ := List.mem_filterMap.mp h
  cases m <;> simp [toBasis] at hm

def conjugator : Move → Verify.F × Verify.F
  | .m6 => (Verify.x,1)
  | .m7 => (Verify.x⁻¹,1)
  | .m8 => (Verify.y,1)
  | .m9 => (Verify.y⁻¹,1)
  | .m10 => (1,Verify.x)
  | .m11 => (1,Verify.x⁻¹)
  | .m12 => (1,Verify.y)
  | .m13 => (1,Verify.y⁻¹)
  | _ => (1,1)

def accum : List Move → Verify.F × Verify.F → Verify.F × Verify.F
  | [], a => a
  | m::ms, a => accum ms ((conjugator m).1*a.1,(conjugator m).2*a.2)

def conjOf (ms : List Move) : Verify.F × Verify.F := accum ms (1,1)

private theorem c_step (m : Move) (h : 6≤moveId m) (p : GroupState) :
    groupStep m p=lastBlock p (conjugator m).1 (conjugator m).2 := by
  rcases p with ⟨a,b⟩
  cases m <;> first
    | solve | simp [moveId] at h
    | simp [groupStep,conjugator,lastBlock,Verify.X,Verify.Y]

private theorem block_comp (p : GroupState) (a b c d : Verify.F) :
    lastBlock (lastBlock p a b) c d=lastBlock p (c*a) (d*b) := by
  apply Prod.ext <;> simp only [lastBlock] <;> group

theorem c_run_accum (ms : List Move) (hc : COnly ms) (p : GroupState) (a : Verify.F×Verify.F) :
    groupRun ms (lastBlock p a.1 a.2)=lastBlock p (accum ms a).1 (accum ms a).2 := by
  induction ms generalizing a with
  | nil => rfl
  | cons m ms ih =>
    change groupRun ms (groupStep m (lastBlock p a.1 a.2))=_
    rw [c_step m (hc m (List.mem_cons_self ..)),block_comp]
    exact ih (fun x hx => hc x (List.mem_cons_of_mem m hx)) ((conjugator m).1*a.1,(conjugator m).2*a.2)

theorem c_run (ms : List Move) (hc : COnly ms) (p : GroupState) :
    groupRun ms p=lastBlock p (conjOf ms).1 (conjOf ms).2 := by
  simpa only [lastBlock,one_mul,inv_one,mul_one,conjOf] using c_run_accum ms hc p (1,1)

theorem accum_append (ms ns : List Move) (p : Verify.F×Verify.F) :
    accum (ms++ns) p=accum ns (accum ms p) := by
  induction ms generalizing p with
  | nil => rfl
  | cons a t ih => exact ih _

/-- Order check with a noncommuting pair on the left and a genuinely
independent factor on the right. This would reject a right-fold accumulator. -/
theorem mixed_conjugator_control :
    conjOf [.m6,.m12,.m8]=(Verify.y*Verify.x,Verify.y) := by
  simp [conjOf,accum,conjugator]

end
open Lean in
run_cmd do
  for d in [``n_run,``n_length,``swap_not_in_basis,``c_run_accum,``c_run,
      ``accum_append,``mixed_conjugator_control] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RawCN
