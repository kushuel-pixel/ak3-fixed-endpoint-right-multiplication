import AK3LeadingNCyclicRaw

namespace AK3.LeadingN
open AK3.Class31Orbit (fQuot)
open AK3.RestartExit (rowsGroup row1_mem row2_mem basisRun lastBlock basis_closure degree xY)
open AK3.RestartHistory (Move)
open AK3.WeightedExit (r SameUpTo HasSurvivingRow)
noncomputable section

def SeedPower (s u : fQuot) : Prop := ∃ (c : fQuot) (e : ℤ), u=c*s^e*c⁻¹

private theorem transported {s u v : fQuot} (hu : SeedPower s u) (nontriv : u≠1)
    (hv : SameUpTo u v) : SeedPower s v ∧ v≠1 := by
  obtain ⟨a,e,he⟩ := hu
  obtain ⟨c,h|h⟩ := hv
  · constructor
    · refine ⟨c*a,e,?_⟩
      rw [h,he]
      group
    · intro h1
      apply nontriv
      rw [h] at h1
      calc
        _ = c⁻¹*(c*u*c⁻¹)*c := by group
        _ = _ := by rw [h1]; group
  · constructor
    · refine ⟨c*a,-e,?_⟩
      rw [h,he,zpow_neg]
      group
    · intro h1
      apply nontriv
      rw [h] at h1
      apply inv_eq_one.mp
      calc
        _ = c⁻¹*(c*u⁻¹*c⁻¹)*c := by group
        _ = _ := by rw [h1]; group

private theorem preblock_rows (a b : fQuot) (n : List Move) :
    let p := lastBlock (basisRun n (1,r)) a b
    SeedPower r p.1 ∧ SeedPower r p.2 := by
  let p := basisRun n ((1:fQuot),r)
  have sub : rowsGroup p≤Subgroup.closure {r} := by
    unfold p
    rw [basis_closure]
    apply (Subgroup.closure_le _).2
    intro w hw
    rcases (show w=1 ∨ w=r by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hw)
      with h|h
    · rw [h]; exact (Subgroup.closure ({r}:Set fQuot)).one_mem
    · rw [h]; exact Subgroup.mem_closure_singleton_self r
  obtain ⟨i,hi⟩ := Subgroup.mem_closure_singleton.mp (sub (row1_mem p))
  obtain ⟨j,hj⟩ := Subgroup.mem_closure_singleton.mp (sub (row2_mem p))
  exact ⟨⟨a,i,congrArg (fun w => a*w*a⁻¹) hi.symm⟩,
    ⟨b,j,congrArg (fun w => b*w*b⁻¹) hj.symm⟩⟩

private theorem terminal_seed_contra (p : fQuot×fQuot) (c d : fQuot) (ns : List Move) (k : ℤ)
    (h : basisRun ns (lastBlock p c d)=(1,xY k))
    (hs : (SeedPower r p.1 ∧ p.1≠1) ∨ (SeedPower r p.2 ∧ p.2≠1)) : False := by
  let q := lastBlock p c d
  have sub : rowsGroup q≤Subgroup.closure {xY k} := by
    rw [←basis_closure ns q,h]
    apply (Subgroup.closure_le _).2
    intro u hu
    rcases (show u=1 ∨ u=xY k by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hu)
      with hu|hu
    · rw [hu]; exact (Subgroup.closure ({xY k}:Set fQuot)).one_mem
    · rw [hu]; exact Subgroup.mem_closure_singleton_self (xY k)
  have impossible (w g : fQuot) (seed : SeedPower r w) (nontriv : w≠1)
      (hw : g*w*g⁻¹∈rowsGroup q) : False := by
    obtain ⟨a,e,he⟩ := seed
    obtain ⟨b,hb⟩ := Subgroup.mem_closure_singleton.mp (sub hw)
    have nz : e≠0 := by
      intro e0
      rw [e0,zpow_zero,mul_one,mul_inv_cancel] at he
      exact nontriv he
    rw [he] at hb
    have hb' : (xY k)^b=(g*a)*r^e*(g*a)⁻¹ := by rw [hb]; group
    have eq := congrArg (height degree) hb'
    rw [height_conj,height_power degree r AK3.RawCN.r_height,
      height_power degree _ (AK3.RawCN.xy_height k)] at eq
    rw [eq] at hb'
    apply AK3.WeightedExit.HNNBinding.r_power_not_conj_xy k e nz (g*a)⁻¹
    calc
      _ = (g*a)⁻¹*((g*a)*r^e*(g*a)⁻¹)*(g*a) := by group
      _ = _ := by rw [←hb']; group
  rcases hs with hs|hs
  · exact impossible p.1 c hs.1 hs.2 (row1_mem q)
  · exact impossible p.2 d hs.1 hs.2 (row2_mem q)

/-- No cyclicity requirement: any nontrivial row from immediately after C1
which survives N1 up to inverse/conjugacy (possibly in the other slot)
provides the power obstruction for the final C/N. -/
theorem leading_two_survivor (a b c d : fQuot) (n₀ n₁ n₂ : List Move) (k : ℤ)
    (h : HasSurvivingRow (lastBlock (basisRun n₀ (1,r)) a b) (leadingMiddle r a b n₀ n₁)) :
    basisRun n₂ (lastBlock (leadingMiddle r a b n₀ n₁) c d)≠(1,xY k) := by
  intro hit
  obtain ⟨h₁,h₂⟩ := preblock_rows a b n₀
  apply terminal_seed_contra _ _ _ _ _ hit
  rcases h with ⟨h,hh|hh⟩|⟨h,hh|hh⟩
  · exact Or.inl (transported h₁ h hh)
  · exact Or.inr (transported h₁ h hh)
  · exact Or.inl (transported h₂ h hh)
  · exact Or.inr (transported h₂ h hh)

end
open Lean in
run_cmd do
  let used ← Lean.collectAxioms ``leading_two_survivor
  unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
    throwError m!"Unexpected axioms: {used}"
end AK3.LeadingN
