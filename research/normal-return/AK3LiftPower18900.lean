import AK3LiftPower180
import AK3LiftRowWords

/-! Restrictions on k = 18900*n, also valid after reordering the row letters. -/
namespace AK3.Lift.Power18900
open AK3.Lift.DeepReturn AK3.Lift.RowBlocks AK3.Lift.MiddleWord AK3.SSeven.Endpoint
open Power180 (Probe)

private structure Entry where
  q : ℕ
  j : ℕ
  probe : Probe

private def oldEdges : Entry :=
  ⟨4, 3, ⟨17, 16, 12,
    ⟨!![0,14;1,3], !![1,1;11,0], by decide +kernel, by decide +kernel⟩,
    ⟨!![12,4;0,6], !![10,16;0,3], by decide +kernel, by decide +kernel⟩,
    !![10,3;5,12], 1⟩⟩

/-- q,j refer to n. In the embedded probe, the period and residue refer to k itself.
Reducing 18900*n modulo this smaller period avoids expanding long free words. -/
private def entries : List Entry := [
  oldEdges,
  ⟨2, 1, ⟨281, 280, 140,
    ⟨!![183,1;243,1], !![192,89;271,11], by decide +kernel, by decide +kernel⟩,
    ⟨!![174,0;0,260], !![21,0;0,107], by decide +kernel, by decide +kernel⟩,
    !![261,121;41,50], 1⟩⟩,
  ⟨8, 2, ⟨31, 32, 8,
    ⟨!![0,28;1,4], !![22,1;10,0], by decide +kernel, by decide +kernel⟩,
    ⟨!![17,12;19,0], !![0,18;13,21], by decide +kernel, by decide +kernel⟩,
    !![13,1;29,12], 3⟩⟩,
  ⟨8, 6, ⟨193, 96, 24,
    ⟨!![127,1;91,1], !![59,134;35,159], by decide +kernel, by decide +kernel⟩,
    ⟨!![12,0;0,16], !![177,0;0,181], by decide +kernel, by decide +kernel⟩,
    !![160,55;169,74], 192⟩⟩,
  ⟨11, 1, ⟨43, 11, 2,
    ⟨!![0,42;1,5], !![5,1;42,0], by decide +kernel, by decide +kernel⟩,
    ⟨!![27,0;40,8], !![8,0;3,27], by decide +kernel, by decide +kernel⟩,
    !![0,21;2,29], 42⟩⟩,
  ⟨11, 3, ⟨197, 198, 72,
    ⟨!![0,195;1,14], !![7,1;98,0], by decide +kernel, by decide +kernel⟩,
    ⟨!![146,0;127,26], !![112,0;150,144], by decide +kernel, by decide +kernel⟩,
    !![40,95;150,179], 2⟩⟩,
  ⟨11, 4, ⟨131, 33, 30,
    ⟨!![0,130;1,62], !![62,1;130,0], by decide +kernel, by decide +kernel⟩,
    ⟨!![42,23;74,0], !![0,108;57,42], by decide +kernel, by decide +kernel⟩,
    !![73,107;118,33], 1⟩⟩,
  ⟨11, 5, ⟨67, 11, 10,
    ⟨!![0,66;1,1], !![1,1;66,0], by decide +kernel, by decide +kernel⟩,
    ⟨!![0,38;37,63], !![63,29;30,0], by decide +kernel, by decide +kernel⟩,
    !![49,22;12,56], 1⟩⟩,
  ⟨11, 6, ⟨461, 462, 210,
    ⟨!![84,1;112,1], !![214,247;4,458], by decide +kernel, by decide +kernel⟩,
    ⟨!![283,0;0,12], !![101,0;0,269], by decide +kernel, by decide +kernel⟩,
    !![441,106;310,18], 433⟩⟩,
  ⟨11, 7, ⟨199, 33, 3,
    ⟨!![0,198;1,14], !![14,1;198,0], by decide +kernel, by decide +kernel⟩,
    ⟨!![83,63;0,12], !![12,136;0,83], by decide +kernel, by decide +kernel⟩,
    !![144,54;64,147], 1⟩⟩,
  ⟨11, 8, ⟨43, 44, 16,
    ⟨!![0,41;1,12], !![6,1;21,0], by decide +kernel, by decide +kernel⟩,
    ⟨!![12,36;19,0], !![0,34;6,3], by decide +kernel, by decide +kernel⟩,
    !![13,2;40,3], 2⟩⟩,
  ⟨11, 9, ⟨109, 110, 40,
    ⟨!![0,107;1,30], !![15,1;54,0], by decide +kernel, by decide +kernel⟩,
    ⟨!![100,0;101,83], !![12,0;55,88], by decide +kernel, by decide +kernel⟩,
    !![37,13;33,47], 2⟩⟩,
  ⟨11, 10, ⟨89, 44, 20,
    ⟨!![0,88;1,25], !![25,1;88,0], by decide +kernel, by decide +kernel⟩,
    ⟨!![53,85;67,0], !![0,4;22,53], by decide +kernel, by decide +kernel⟩,
    !![37,81;37,69], 88⟩⟩,
  ⟨13, 1, ⟨131, 65, 50,
    ⟨!![0,130;1,28], !![28,1;130,0], by decide +kernel, by decide +kernel⟩,
    ⟨!![101,103;0,48], !![48,28;0,101], by decide +kernel, by decide +kernel⟩,
    !![9,39;62,65], 130⟩⟩,
  ⟨13, 2, ⟨79, 13, 9,
    ⟨!![0,78;1,35], !![35,1;78,0], by decide +kernel, by decide +kernel⟩,
    ⟨!![22,0;4,18], !![18,0;75,22], by decide +kernel, by decide +kernel⟩,
    !![72,15;68,46], 78⟩⟩,
  ⟨13, 3, ⟨157, 52, 20,
    ⟨!![0,155;1,8], !![4,1;78,0], by decide +kernel, by decide +kernel⟩,
    ⟨!![0,85;137,119], !![77,102;133,0], by decide +kernel, by decide +kernel⟩,
    !![133,57;143,7], 1⟩⟩,
  ⟨13, 4, ⟨131, 130, 70,
    ⟨!![0,129;1,46], !![23,1;65,0], by decide +kernel, by decide +kernel⟩,
    ⟨!![49,0;76,125], !![123,0;117,109], by decide +kernel, by decide +kernel⟩,
    !![2,68;100,126], 1⟩⟩,
  ⟨13, 5, ⟨53, 13, 3,
    ⟨!![0,52;1,13], !![13,1;52,0], by decide +kernel, by decide +kernel⟩,
    ⟨!![0,37;10,22], !![22,16;43,0], by decide +kernel, by decide +kernel⟩,
    !![17,22;21,21], 1⟩⟩,
  ⟨13, 6, ⟨131, 13, 1,
    ⟨!![0,130;1,64], !![64,1;130,0], by decide +kernel, by decide +kernel⟩,
    ⟨!![2,42;0,66], !![66,89;0,2], by decide +kernel, by decide +kernel⟩,
    !![17,21;67,52], 130⟩⟩,
  ⟨13, 7, ⟨467, 234, 90,
    ⟨!![130,1;311,1], !![129,338;43,425], by decide +kernel, by decide +kernel⟩,
    ⟨!![111,0;0,234], !![345,0;0,2], by decide +kernel, by decide +kernel⟩,
    !![360,271;431,298], 67⟩⟩,
  ⟨13, 8, ⟨53, 13, 10,
    ⟨!![0,52;1,6], !![6,1;52,0], by decide +kernel, by decide +kernel⟩,
    ⟨!![15,2;0,46], !![46,51;0,15], by decide +kernel, by decide +kernel⟩,
    !![15,3;44,23], 1⟩⟩,
  ⟨13, 9, ⟨53, 52, 8,
    ⟨!![0,51;1,24], !![12,1;26,0], by decide +kernel, by decide +kernel⟩,
    ⟨!![51,5;0,31], !![26,30;0,12], by decide +kernel, by decide +kernel⟩,
    !![17,38;51,5], 1⟩⟩,
  ⟨13, 10, ⟨53, 26, 6,
    ⟨!![0,52;1,23], !![23,1;52,0], by decide +kernel, by decide +kernel⟩,
    ⟨!![39,45;20,0], !![0,8;33,39], by decide +kernel, by decide +kernel⟩,
    !![48,9;11,33], 52⟩⟩,
  ⟨13, 11, ⟨157, 26, 4,
    ⟨!![0,156;1,67], !![67,1;156,0], by decide +kernel, by decide +kernel⟩,
    ⟨!![139,148;35,0], !![0,9;122,139], by decide +kernel, by decide +kernel⟩,
    !![124,23;127,97], 156⟩⟩,
  ⟨13, 12, ⟨79, 39, 15,
    ⟨!![0,78;1,21], !![21,1;78,0], by decide +kernel, by decide +kernel⟩,
    ⟨!![27,0;9,41], !![41,0;70,27], by decide +kernel, by decide +kernel⟩,
    !![64,34;40,62], 1⟩⟩,
  ⟨17, 1, ⟨103, 102, 30,
    ⟨!![0,100;1,42], !![14,1;34,0], by decide +kernel, by decide +kernel⟩,
    ⟨!![98,0;36,59], !![41,0;71,7], by decide +kernel, by decide +kernel⟩,
    !![49,49;101,38], 1⟩⟩,
  ⟨17, 2, ⟨101, 102, 60,
    ⟨!![0,99;1,14], !![7,1;50,0], by decide +kernel, by decide +kernel⟩,
    ⟨!![29,32;32,0], !![0,60;60,34], by decide +kernel, by decide +kernel⟩,
    !![76,96;65,21], 2⟩⟩,
  ⟨17, 3, ⟨67, 68, 56,
    ⟨!![0,65;1,26], !![13,1;33,0], by decide +kernel, by decide +kernel⟩,
    ⟨!![39,4;52,0], !![0,58;17,4], by decide +kernel, by decide +kernel⟩,
    !![65,25;44,52], 2⟩⟩,
  ⟨17, 4, ⟨613, 612, 324,
    ⟨!![219,1;63,1], !![279,334;200,414], by decide +kernel, by decide +kernel⟩,
    ⟨!![122,0;0,45], !![407,0;0,109], by decide +kernel, by decide +kernel⟩,
    !![20,587;150,58], 1⟩⟩,
  ⟨17, 5, ⟨103, 51, 48,
    ⟨!![0,102;1,15], !![15,1;102,0], by decide +kernel, by decide +kernel⟩,
    ⟨!![0,30;24,13], !![13,73;79,0], by decide +kernel, by decide +kernel⟩,
    !![48,81;96,44], 102⟩⟩,
  ⟨17, 6, ⟨103, 34, 10,
    ⟨!![0,100;1,1], !![69,1;34,0], by decide +kernel, by decide +kernel⟩,
    ⟨!![0,100;10,65], !![88,31;34,0], by decide +kernel, by decide +kernel⟩,
    !![53,41;58,8], 1⟩⟩,
  ⟨17, 7, ⟨101, 34, 6,
    ⟨!![0,99;1,9], !![55,1;50,0], by decide +kernel, by decide +kernel⟩,
    ⟨!![32,59;40,0], !![0,48;12,51], by decide +kernel, by decide +kernel⟩,
    !![14,55;7,6], 26⟩⟩,
  ⟨17, 8, ⟨67, 68, 36,
    ⟨!![0,65;1,9], !![38,1;33,0], by decide +kernel, by decide +kernel⟩,
    ⟨!![59,0;1,1], !![25,0;42,1], by decide +kernel, by decide +kernel⟩,
    !![21,65;50,40], 2⟩⟩,
  ⟨17, 9, ⟨101, 17, 15,
    ⟨!![0,100;1,26], !![26,1;100,0], by decide +kernel, by decide +kernel⟩,
    ⟨!![8,14;36,0], !![0,87;65,8], by decide +kernel, by decide +kernel⟩,
    !![19,31;82,86], 1⟩⟩,
  ⟨17, 10, ⟨67, 68, 28,
    ⟨!![0,65;1,27], !![47,1;33,0], by decide +kernel, by decide +kernel⟩,
    ⟨!![0,30;64,61], !![58,22;38,0], by decide +kernel, by decide +kernel⟩,
    !![29,1;31,15], 2⟩⟩,
  ⟨17, 11, ⟨103, 34, 24,
    ⟨!![0,100;1,15], !![5,1;34,0], by decide +kernel, by decide +kernel⟩,
    ⟨!![0,13;89,36], !![50,22;8,0], by decide +kernel, by decide +kernel⟩,
    !![41,23;75,12], 1⟩⟩,
  ⟨17, 12, ⟨67, 68, 20,
    ⟨!![0,65;1,22], !![11,1;33,0], by decide +kernel, by decide +kernel⟩,
    ⟨!![60,0;29,25], !![19,0;53,59], by decide +kernel, by decide +kernel⟩,
    !![36,53;46,38], 2⟩⟩,
  ⟨17, 13, ⟨67, 17, 16,
    ⟨!![0,66;1,1], !![1,1;66,0], by decide +kernel, by decide +kernel⟩,
    ⟨!![20,22;3,0], !![0,45;64,20], by decide +kernel, by decide +kernel⟩,
    !![7,41;13,38], 66⟩⟩,
  ⟨17, 14, ⟨67, 34, 12,
    ⟨!![0,66;1,15], !![15,1;66,0], by decide +kernel, by decide +kernel⟩,
    ⟨!![61,28;55,0], !![0,39;12,61], by decide +kernel, by decide +kernel⟩,
    !![30,52;33,55], 66⟩⟩,
  ⟨17, 15, ⟨103, 34, 8,
    ⟨!![0,100;1,41], !![48,1;34,0], by decide +kernel, by decide +kernel⟩,
    ⟨!![0,21;26,49], !![25,4;54,0], by decide +kernel, by decide +kernel⟩,
    !![54,99;37,45], 1⟩⟩,
  ⟨17, 16, ⟨239, 119, 21,
    ⟨!![3,1;140,1], !![157,82;8,232], by decide +kernel, by decide +kernel⟩,
    ⟨!![5,0;0,169], !![48,0;0,99], by decide +kernel, by decide +kernel⟩,
    !![61,216;153,230], 238⟩⟩]

private def Entry.Valid (c : Entry) : Prop :=
  c.probe.Verified 1 ∧ (c.probe.period : ℤ) ∣ 18900*c.q ∧
    ((18900*c.j : ℤ) % c.probe.period) = c.probe.residue

private instance (c : Entry) : Decidable c.Valid := by unfold Entry.Valid; infer_instance

set_option maxRecDepth 8000 in
private theorem verified : ∀ c ∈ entries, c.Valid := by
  unfold entries
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  decide +kernel

private theorem Entry.excludes {c : Entry} (ok : c.Valid) {n : ℤ} (hit : n % c.q = c.j) :
    ¬ Matches (powerCandidate (18900*n)) r e := by
  obtain ⟨matrix,⟨d,hd⟩,residue⟩ := ok
  have split := Int.emod_add_mul_ediv n c.q
  rw [hit] at split
  have decomp : 18900*n = 18900*c.j + (c.probe.period : ℤ)*(d*(n/c.q)) := by
    calc
      _ = 18900*((c.j : ℤ) + c.q*(n/c.q)) := congrArg (18900*·) split.symm
      _ = _ := by rw [mul_add,← mul_assoc (18900 : ℤ),hd,mul_assoc]
  have rem : (18900*n) % c.probe.period = c.probe.residue := by simpa [decomp] using residue
  simpa only [Nat.cast_one,one_mul] using Probe.excludes matrix (t := 18900*n) rem

private def covers (q j : ℕ) : Bool := entries.any fun c => c.q == q && c.j == j

private def passes (n : ℤ) : Bool := entries.all fun c => decide (n % c.q ≠ (c.j : ℤ))

private theorem passes_of_match {n : ℤ} (right : Matches (powerCandidate (18900*n)) r e) :
    passes n = true := by
  apply List.all_eq_true.mpr
  intro c hc
  exact decide_eq_true (fun h => Entry.excludes (verified c hc) h right)

private theorem avoids {n : ℤ} (pass : passes n = true)
    {q j : ℕ} (covered : covers q j = true) : n % (q : ℤ) ≠ (j : ℤ) := by
  obtain ⟨c,hc,hit⟩ := List.any_eq_true.mp covered
  obtain ⟨hq,hj⟩ := Bool.and_eq_true_iff.mp hit
  rw [← beq_iff_eq.mp hq,← beq_iff_eq.mp hj]
  exact of_decide_eq_true (List.all_eq_true.mp pass c hc)

private theorem coverage :
    (∀ j : Fin 11, j.val ≠ 0 → j.val ≠ 2 → covers 11 j.val = true) ∧
    (∀ j : Fin 13, j.val ≠ 0 → covers 13 j.val = true) ∧
    (∀ j : Fin 17, j.val ≠ 0 → covers 17 j.val = true) ∧
    covers 2 1 = true ∧ covers 8 2 = true ∧ covers 8 6 = true := by decide +kernel

/-- One modulus-17 matrix pair excludes both endpoints of the preceding interval. -/
theorem old_boundary_class {n : ℤ} (h : n % 4 = 3) : ¬ Block (powerCandidate (18900*n)) r e := by
  intro block
  have pass := passes_of_match ((block_iff_matches ..).mp block)
  exact avoids pass (q := 4) (j := 3) (by decide +kernel) h

/-- Move the inserted power by the ambient generator X before using it. -/
def conjugatedPower (k : ℤ) : F := f*X*r^k*X⁻¹

theorem conjugated_left (k : ℤ) : Block r f (conjugatedPower k) := by
  apply (block_iff_matches ..).mpr
  refine ⟨false,?_⟩
  change IsConj (rowProjection r f) (rowProjection r (f*X*r^k*X⁻¹))
  have self : rowProjection r r = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_singleton r))
  simp only [map_mul,map_zpow,map_inv,self,one_zpow,mul_one,mul_inv_cancel_right]
  exact IsConj.refl _

private abbrev straight := oldEdges.probe.action

private def turned : F →* (Power54.M 17)ˣ := FreeGroup.lift fun i =>
  if i = 0 then ⟨!![0,14;1,1], !![6,1;11,0], by decide +kernel, by decide +kernel⟩
  else ⟨!![2,15;0,2], !![9,9;0,9], by decide +kernel, by decide +kernel⟩

private theorem direct_images : (straight r)^16 = 1 ∧ straight f * (straight r)^12 = 1 ∧
    ¬ Commute (straight f * straight X * (straight r)^12 * (straight X)⁻¹) (straight r) := by
  unfold Commute SemiconjBy
  decide +kernel

private theorem turned_images : (turned r)^16 = 1 ∧
    turned f * turned X * (turned r)^12 * (turned X)⁻¹ = 1 ∧
    (turned r).val.trace = 15 ∧ (turned e).val.trace = 7 := by decide +kernel

/-- This admissible detour is genuinely outside the subgroup generated by the two starting rows.
The original modulus-17 probe witnesses this. -/
theorem conjugated_outside_rows {k : ℤ} (residue : k%16 = 12) :
    ¬ ∃ w : F, RowWords.fromRows w = conjugatedPower k := by
  have powAt : (straight r)^k = (straight r)^12 := by
    rw [zpow_eq_zpow_emod' k direct_images.1]
    change (straight r)^(k % 16) = _
    rw [residue]; rfl
  have nf : ¬ Commute (straight (conjugatedPower k)) (straight r) := by
    simpa only [conjugatedPower,map_mul,map_zpow,map_inv,powAt] using direct_images.2.2
  rintro ⟨w,eq⟩
  have hf : straight f = (straight r)^(-12 : ℤ) := by
    rw [zpow_neg]; exact eq_inv_of_mul_eq_one_left direct_images.2.1
  rw [← eq,RowWords.cyclic_image straight (straight r) (-12) 1 hf (by simp) w] at nf
  exact nf ((Commute.refl _).zpow_left _)

/-- A different probe over the same field kills the detour itself. -/
theorem conjugated_right_excluded {k : ℤ} (residue : k%16 = 12) : ¬ Block (conjugatedPower k) r e := by
  have powAt : (turned r)^k = (turned r)^12 := by
    rw [zpow_eq_zpow_emod' k turned_images.1]
    change (turned r)^(k % 16) = _
    rw [residue]; rfl
  have killed : turned (conjugatedPower k) = 1 := by
    simpa only [conjugatedPower,map_mul,map_zpow,map_inv,powAt] using turned_images.2.1
  intro right
  have left := (block_iff_matches ..).mp (conjugated_left k)
  have conj := (right_iff_conj left).mp ((block_iff_matches ..).mp right)
  have tr := Power48.trace_of_conjugate (conj_in_image turned killed conj)
  change (turned r).val.trace = (turned e).val.trace at tr
  rw [turned_images.2.2.1,turned_images.2.2.2] at tr
  exact (by decide : (15 : ZMod 17) ≠ 7) tr

private theorem dvd_of_residues {q : ℕ} (pos : 0 < q) (n : ℤ)
    (avoid : ∀ j : Fin q, j.val ≠ 0 → n % (q : ℤ) ≠ (j.val : ℤ)) : (q : ℤ) ∣ n := by
  have lower := Int.emod_nonneg n (by omega : (q : ℤ) ≠ 0)
  have upper := Int.emod_lt_of_pos n (by omega : (0 : ℤ) < q)
  let j : Fin q := ⟨(n % (q : ℤ)).toNat,by omega⟩
  have rep : (j.val : ℤ) = n % (q : ℤ) := by dsimp [j]; omega
  apply Int.dvd_of_emod_eq_zero
  by_contra h
  exact avoid j (by omega) rep.symm

private theorem four_dvd {n : ℤ} (odd : n%2 ≠ 1) (two : n%8 ≠ 2) (six : n%8 ≠ 6) :
    4 ∣ n := by omega

private theorem forced_factor {n : ℤ} (pass : passes n = true) (old : n % 11 ≠ 2) : (9724 : ℤ) ∣ n := by
  obtain ⟨table₁₁,table₁₃,table₁₇,odd,two,six⟩ := coverage
  have div₁₁ : (11 : ℤ) ∣ n := by
    apply dvd_of_residues (q := 11) (by decide)
    intro j hj
    by_cases h : j.val = 2
    · simpa [h] using old
    · exact avoids pass (table₁₁ j hj h)
  have div₁₃ := dvd_of_residues (q := 13) (by decide) n (fun j hj => avoids pass (table₁₃ j hj))
  have div₁₇ := dvd_of_residues (q := 17) (by decide) n (fun j hj => avoids pass (table₁₇ j hj))
  have div₄ := four_dvd (avoids pass odd) (avoids pass two) (avoids pass six)
  exact lcm_dvd div₄ (lcm_dvd div₁₁ (lcm_dvd div₁₃ div₁₇))

private theorem multiples_pass (a : ℤ) : passes (9724*a) = true := by
  have check : entries.all (fun c => decide ((c.q : ℤ) ∣ 19448 ∧ (0 : ℤ)%c.q ≠ c.j ∧
      (9724 : ℤ)%c.q ≠ c.j)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro c hc
  obtain ⟨divides,zero,half⟩ := of_decide_eq_true (List.all_eq_true.mp check c hc)
  apply decide_eq_true
  rw [← Int.emod_emod_of_dvd (9724*a) divides]
  have phase : (9724*a)%19448 = 0 ∨ (9724*a)%19448 = 9724 := by omega
  rcases phase with h|h <;> rwa [h]

def survivesHere (k : ℤ) : Bool := Power180.survivesHere k && passes (k/18900)

/-- Exact for the previous finite tests together with this table. -/
theorem survives_iff (k : ℤ) : survivesHere k = true ↔ (183783600 : ℤ) ∣ k := by
  simp only [survivesHere,Bool.and_eq_true,Power180.survives_iff]
  constructor
  · rintro ⟨⟨⟨n,rfl⟩,_,old⟩,pass⟩
    have factor := forced_factor (n := n) (by simpa using pass) (by simpa using old)
    omega
  · rintro ⟨a,rfl⟩
    exact ⟨⟨by omega,by omega,by omega⟩,by
      rw [show 183783600*a / 18900 = 9724*a by omega]
      exact multiples_pass a⟩

theorem necessary {k : ℤ} (right : Block (powerCandidate k) r e) : k ≠ 0 ∧ (183783600 : ℤ) ∣ k := by
  have matchRight := (block_iff_matches ..).mp right
  obtain ⟨nz,⟨n,rfl⟩,_,old⟩ := Power180.necessary matchRight
  have factor := forced_factor (passes_of_match matchRight) (by simpa using old)
  exact ⟨nz,by omega⟩

/-- The restriction also applies to all orderings and signed occurrences of the two rows. -/
theorem necessary_for_row_words {w : F} (left : Block r f (RowWords.fromRows w))
    (right : Block (RowWords.fromRows w) r e) :
    (ex w = 1 ∨ ex w = -1) ∧ ey w ≠ 0 ∧ (183783600 : ℤ) ∣ ey w := by
  have sign := (RowWords.left_iff w).mp left
  have h := necessary (RowWords.reduces_to_power left right)
  refine ⟨sign,?_⟩
  rcases sign with pos|neg
  · simpa [pos] using h
  · simpa [neg] using h

theorem interval_excluded {k : ℤ} (lo : -183783600 < k) (hi : k < 183783600) :
    ¬ Block (powerCandidate k) r e := by
  intro h
  obtain ⟨nz,divides⟩ := necessary h
  omega

theorem interval_excluded_for_row_words {w : F} (left : Block r f (RowWords.fromRows w))
    (lo : -183783600 < ey w) (hi : ey w < 183783600) : ¬ Block (RowWords.fromRows w) r e := by
  intro right
  obtain ⟨_,nz,divides⟩ := necessary_for_row_words left right
  omega

open scoped commutatorElement in
theorem necessary_for_commutator_errors {u : F} {k : ℤ}
    (err : (powerCandidate k)⁻¹*u ∈ rowNormal ⁅f,r⁆) (right : Block u r e) :
    k ≠ 0 ∧ (183783600 : ℤ) ∣ k :=
  necessary (RowWords.power_of_commutator_error err right)

open Lean in
run_cmd do
  for n in [``verified,``coverage,``old_boundary_class,``conjugated_left,
      ``conjugated_outside_rows,``conjugated_right_excluded,``survives_iff,``necessary,``necessary_for_row_words,
      ``interval_excluded,``interval_excluded_for_row_words,``necessary_for_commutator_errors] do
    let axs ← Lean.collectAxioms n
    unless axs.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"unexpected axioms for {n}: {axs}"
    logInfo m!"{n}: {axs}"

end AK3.Lift.Power18900
