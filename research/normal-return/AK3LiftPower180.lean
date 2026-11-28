import AK3LiftPower54

/-! Work on the remaining lattice k = 180*t, using the image of r^180 as one step. -/
namespace AK3.Lift.Power180
open AK3.Lift.DeepReturn AK3.Lift.RowBlocks AK3.Lift.MiddleWord
open Power54 (M)

/-- At a chosen stride, the stored step is the matrix of that power of r.
The period-th power of the step is a scalar multiple of the identity. -/
structure Probe where
  p : ℕ
  period : ℕ
  residue : ℕ
  x : (M p)ˣ
  y : (M p)ˣ
  step : M p
  scalar : ZMod p

def Probe.action (c : Probe) : F →* (M c.p)ˣ := FreeGroup.lift fun i => if i = 0 then c.x else c.y

def mod43At1 : Probe :=
  ⟨43, 7, 1,
   ⟨!![0,41;1,7], !![25,1;21,0], by decide +kernel, by decide +kernel⟩,
   ⟨!![39,0;21,8], !![32,0;2,27], by decide +kernel, by decide +kernel⟩,
   !![22,5;40,35], 1⟩

def mod29At2 : Probe :=
  ⟨29, 7, 2,
   ⟨!![0,28;1,8], !![8,1;28,0], by decide +kernel, by decide +kernel⟩,
   ⟨!![3,0;2,10], !![10,0;27,3], by decide +kernel, by decide +kernel⟩,
   !![6,4;23,1], 1⟩

def mod83At4 : Probe :=
  ⟨83, 7, 4,
   ⟨!![0,81;1,6], !![3,1;41,0], by decide +kernel, by decide +kernel⟩,
   ⟨!![56,0;19,54], !![43,0;11,20], by decide +kernel, by decide +kernel⟩,
   !![36,51;59,25], 66⟩

def mod41At5 : Probe :=
  ⟨41, 7, 5,
   ⟨!![0,40;1,10], !![10,1;40,0], by decide +kernel, by decide +kernel⟩,
   ⟨!![2,12;17,0], !![0,29;24,2], by decide +kernel, by decide +kernel⟩,
   !![3,21;37,27], 1⟩

def mod151At1 : Probe :=
  ⟨151, 5, 1,
   ⟨!![0,150;1,23], !![23,1;150,0], by decide +kernel, by decide +kernel⟩,
   ⟨!![142,113;0,67], !![67,38;0,142], by decide +kernel, by decide +kernel⟩,
   !![37,60;97,141], 1⟩

def mod101At2 : Probe :=
  ⟨101, 5, 2,
   ⟨!![0,99;1,15], !![58,1;50,0], by decide +kernel, by decide +kernel⟩,
   ⟨!![36,6;36,0], !![0,87;17,84], by decide +kernel, by decide +kernel⟩,
   !![36,74;89,45], 1⟩

def mod149At3 : Probe :=
  ⟨149, 5, 3,
   ⟨!![0,147;1,3], !![76,1;74,0], by decide +kernel, by decide +kernel⟩,
   ⟨!![94,0;46,10], !![65,0;148,15], by decide +kernel, by decide +kernel⟩,
   !![39,141;49,20], 64⟩

def mod101At4 : Probe :=
  ⟨101, 5, 4,
   ⟨!![0,99;1,7], !![54,1;50,0], by decide +kernel, by decide +kernel⟩,
   ⟨!![0,36;17,73], !![72,6;87,0], by decide +kernel, by decide +kernel⟩,
   !![48,22;59,33], 1⟩

def mod107At1 : Probe :=
  ⟨107, 3, 1,
   ⟨!![0,106;1,36], !![36,1;106,0], by decide +kernel, by decide +kernel⟩,
   ⟨!![102,87;91,0], !![0,20;16,102], by decide +kernel, by decide +kernel⟩,
   !![104,14;53,2], 1⟩

def mod107At2 : Probe :=
  ⟨107, 3, 2,
   ⟨!![0,106;1,52], !![52,1;106,0], by decide +kernel, by decide +kernel⟩,
   ⟨!![86,0;106,56], !![56,0;1,86], by decide +kernel, by decide +kernel⟩,
   !![19,80;26,87], 1⟩

def mod97At1 : Probe :=
  ⟨97, 8, 1,
   ⟨!![0,92;1,11], !![41,1;58,0], by decide +kernel, by decide +kernel⟩,
   ⟨!![20,82;0,46], !![34,87;0,19], by decide +kernel, by decide +kernel⟩,
   !![5,78;71,50], 1⟩

def mod131At1 : Probe :=
  ⟨131, 11, 1,
   ⟨!![0,130;1,49], !![49,1;130,0], by decide +kernel, by decide +kernel⟩,
   ⟨!![17,0;32,54], !![54,0;99,17], by decide +kernel, by decide +kernel⟩,
   !![37,28;128,19], 1⟩

private def probes : List Probe :=
  [mod43At1, mod29At2, mod83At4, mod41At5, mod151At1, mod101At2, mod149At3, mod101At4,
   mod107At1, mod107At2, mod97At1, mod131At1]

def Probe.Verified (c : Probe) (stride : ℕ) : Prop :=
  (((c.action r)^stride : (M c.p)ˣ) : M c.p) = c.step ∧
  (c.action f : M c.p) * c.step^c.residue = 1 ∧
  c.step^c.period = Matrix.scalar (Fin 2) c.scalar ∧
  (c.action r : M c.p).trace ≠ (c.action e : M c.p).trace

instance (c : Probe) (stride : ℕ) : Decidable (c.Verified stride) := by unfold Probe.Verified; infer_instance

private theorem verified : ∀ c ∈ probes, c.Verified 180 := by
  unfold probes
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  decide +kernel

set_option maxRecDepth 8000 in
/-- At 180 this probe kills the middle word. The upper-left entry records
which generator witnesses the failure of r^180 to be central. -/
theorem witness180 :
    mod43At1.action (powerCandidate 180) = 1 ∧
    ((((mod43At1.action r)^180 * mod43At1.action X : (M 43)ˣ) : M 43) 0 0) = 5 ∧
    (((mod43At1.action X * (mod43At1.action r)^180 : (M 43)ˣ) : M 43) 0 0) = 6 ∧
    (mod43At1.action r).val.trace = 19 ∧ (mod43At1.action e).val.trace = 26 := by
  rw [powerCandidate,map_mul,map_zpow]
  decide +kernel

theorem Probe.excludes {c : Probe} {stride : ℕ} (ok : c.Verified stride) {t : ℤ} (ht : t % c.period = c.residue) :
    ¬ Matches (powerCandidate (stride*t)) r e := by
  obtain ⟨step,base,period,traces⟩ := ok
  let S := (c.action r)^stride
  have valS : (S : M c.p) = c.step := step
  have atResidue : c.action f * S^c.residue = 1 := by
    apply Units.ext
    simpa only [Units.val_mul,Units.val_pow_eq_pow_val,valS,Units.val_one] using! base
  have atPeriod : S^c.period ∈ Subgroup.center (M c.p)ˣ := by
    apply Power54.central_of_scalar (s := c.scalar)
    simpa only [Units.val_pow_eq_pow_val,valS] using! period
  have core := Power54.central_mul_zpow_at_residue
    (A := c.action f) (B := S) (atResidue ▸ (Subgroup.center (M c.p)ˣ).one_mem) atPeriod ht
  have central : c.action (powerCandidate (stride*t)) ∈ Subgroup.center (M c.p)ˣ := by
    rw [powerCandidate,map_mul,map_zpow,zpow_mul]
    exact core
  intro right
  exact traces (Power48.trace_of_conjugate (central_image_test (power_left _) right c.action
    (fun w => (Subgroup.mem_center_iff.mp central _).symm)))

theorem at_one_eighty : Block r f (powerCandidate 180) ∧ ¬ Block (powerCandidate 180) r e := by
  refine ⟨(block_iff_matches ..).mpr (power_left _),fun h => ?_⟩
  have atOne := Probe.excludes (verified mod43At1 (by simp [probes])) (t := 1) (by decide)
  exact atOne ((block_iff_matches ..).mp h)

def passesFactor (t : ℤ) : Bool := probes.all fun c => decide (t % c.period ≠ (c.residue : ℤ))

private theorem passes_of_match {t : ℤ} (right : Matches (powerCandidate (180*t)) r e) :
    passesFactor t = true := by
  apply List.all_eq_true.mpr
  intro c hc
  exact decide_eq_true (fun h => Probe.excludes (verified c hc) h right)

/-- Combine the old residues on k with the new conditions on the same multiplier t. -/
theorem factor_iff (t : ℤ) :
    ((180*t) % 7 ≠ 1 ∧ (180*t) % 7 ≠ 2 ∧ passesFactor t = true) ↔
      105 ∣ t ∧ t % 8 ≠ 1 ∧ t % 11 ≠ 1 := by
  have seven : ((180*t)%7 ≠ 1 ∧ (180*t)%7 ≠ 2 ∧
      t%7 ≠ 1 ∧ t%7 ≠ 2 ∧ t%7 ≠ 4 ∧ t%7 ≠ 5) ↔ 7 ∣ t := by omega
  have five : (t%5 ≠ 1 ∧ t%5 ≠ 2 ∧ t%5 ≠ 3 ∧ t%5 ≠ 4) ↔ 5 ∣ t := by omega
  have three : (t%3 ≠ 1 ∧ t%3 ≠ 2) ↔ 3 ∣ t := by omega
  have product : (7 ∣ t ∧ 5 ∣ t ∧ 3 ∣ t) ↔ 105 ∣ t := by
    rw [← lcm_dvd_iff,← lcm_dvd_iff]
    rfl
  simp only [passesFactor,probes,List.all_cons,List.all_nil,Bool.and_eq_true,decide_eq_true_eq,
    and_true,mod43At1,mod29At2,mod83At4,mod41At5,mod151At1,mod101At2,mod149At3,mod101At4,
    mod107At1,mod107At2,mod97At1,mod131At1]
  rw [← product,← seven,← five,← three]
  simp only [and_assoc,Nat.cast_ofNat,Nat.cast_one]

def survivesHere (k : ℤ) : Bool := Power54.survivesHere k && passesFactor (k/180)

/-- Express the remaining tests directly on multiples of 18,900. -/
theorem survives_iff (k : ℤ) : survivesHere k = true ↔
    18900 ∣ k ∧ (k/18900) % 8 ≠ 1 ∧ (k/18900) % 11 ≠ 2 := by
  simp only [survivesHere,Bool.and_eq_true,Power54.survives_iff]
  constructor
  · rintro ⟨⟨multiple,h₁,h₂⟩,pass⟩
    obtain ⟨t,rfl⟩ := Int.dvd_of_emod_eq_zero multiple
    obtain ⟨⟨n,rfl⟩,h₈,h₁₁⟩ := (factor_iff t).mp ⟨h₁,h₂,by simpa using pass⟩
    omega
  · rintro ⟨⟨n,rfl⟩,h₈,h₁₁⟩
    have old := (factor_iff (105*n)).mpr ⟨dvd_mul_right 105 n,by omega,by omega⟩
    have eq : 180*(105*n) = 18900*n := by ring
    rw [eq] at old
    exact ⟨⟨by omega,old.1,old.2.1⟩,by simpa [← eq] using old.2.2⟩

theorem necessary {k : ℤ} (right : Matches (powerCandidate k) r e) :
    k ≠ 0 ∧ 18900 ∣ k ∧ (k/18900) % 8 ≠ 1 ∧ (k/18900) % 11 ≠ 2 := by
  obtain ⟨nz,⟨t,rfl⟩,h₁,h₂⟩ := Power54.necessary right
  have pass : survivesHere (180*t) = true := by
    simp only [survivesHere,Bool.and_eq_true,Power54.survives_iff]
    exact ⟨⟨by omega,h₁,h₂⟩,by simpa using passes_of_match right⟩
  exact ⟨nz,(survives_iff _).mp pass⟩

theorem next_positive : survivesHere 56700 = true ∧
    ∀ k : ℤ, 0 < k → k < 56700 → survivesHere k = false := by
  refine ⟨(survives_iff _).mpr (by decide),fun k lo hi => Bool.eq_false_iff.mpr (fun h => ?_)⟩
  obtain ⟨multiple,h₈,h₁₁⟩ := (survives_iff k).mp h
  omega

/-- This entire open interval is excluded for official row blocks. Both endpoints
pass the recorded finite tests. The zero exponent uses the older infinite action. -/
theorem interval_excluded {k : ℤ} (lo : -18900 < k) (hi : k < 56700) :
    ¬ Block (powerCandidate k) r e := by
  intro h
  obtain ⟨nz,multiple,h₈,h₁₁⟩ := necessary ((block_iff_matches ..).mp h)
  omega

theorem boundary_survivors : survivesHere (-18900) = true ∧ survivesHere 56700 = true :=
  ⟨(survives_iff _).mpr (by decide),next_positive.1⟩

open Lean in
run_cmd do
  for n in [``verified,``witness180,``at_one_eighty,``factor_iff,``survives_iff,
      ``necessary,``next_positive,``interval_excluded,``boundary_survivors] do
    let axs ← Lean.collectAxioms n
    unless axs.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"unexpected axioms for {n}: {axs}"
    logInfo m!"{n}: {axs}"

end AK3.Lift.Power180
