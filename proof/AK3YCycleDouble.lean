import AK3YCycleRoutes

namespace AK3.YCycle
open AK3.Class31Orbit (fQuot fPi fy)
open AK3.LeadingN (leadingMiddle height)
open AK3.RestartExit (rowsGroup row1_mem row2_mem basisRun lastBlock basis_closure xY project
  project_basis_run project_block D3 ExcludesEndpoints image_E3 image_D3 degree)
open AK3.WeightedExit (r)
open AK3.Class31Route (S E3 groupRun_append)
open AK3.RawCN (NOnly COnly conjOf basisOf cn_eval rawLeadingMiddle raw_leading_eval word_exclusion)
open AK3.YSeam (relativeFirst)
open Verify.AtomicSemantics (Move groupRun wordRun evalState)
noncomputable section

private theorem powers_pair {G : Type*} [Group G] (s : G) (ns : List AK3.RestartHistory.Move) :
    rowsGroup (basisRun ns ((1:G),s)) ≤ Subgroup.closure ({s}:Set G) := by
  rw [basis_closure]
  apply (Subgroup.closure_le _).2
  intro v hv
  rcases (show v=1 ∨ v=s by
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hv) with rfl|rfl
  · exact (Subgroup.closure ({s}:Set G)).one_mem
  · exact Subgroup.mem_closure_singleton_self _

private theorem unchanged_conj_pow {G : Type*} [Group G] (a s : G) (i m : ℤ) :
    (a*s^i)*s^m*(a*s^i)⁻¹=a*s^m*a⁻¹ := by
  calc
    _ = a*(s^i*s^m)*(s^i)⁻¹*a⁻¹ := by group
    _ = _ := by
      rw [(Commute.zpow_zpow_self s i m).eq]
      group

/-- Independent right multiplication of either first conjugator by a power
of the original nontrivial row has no effect after any leading Nielsen list. -/
theorem leadingMiddle_change_powers {G : Type*} [Group G] (s a b : G) (i t : ℤ)
    (ns ms : List AK3.RestartHistory.Move) :
    leadingMiddle s (a*s^i) (b*s^t) ns ms = leadingMiddle s a b ns ms := by
  let p := basisRun ns ((1:G),s)
  obtain ⟨l,hl⟩ := Subgroup.mem_closure_singleton.mp (powers_pair s ns (row1_mem p))
  obtain ⟨m,hm⟩ := Subgroup.mem_closure_singleton.mp (powers_pair s ns (row2_mem p))
  change basisRun ms (lastBlock p (a*s^i) (b*s^t)) = basisRun ms (lastBlock p a b)
  congr 1
  apply Prod.ext
  · change (a*s^i)*p.1*(a*s^i)⁻¹=a*p.1*a⁻¹
    rw [←hl,unchanged_conj_pow]
  · change (b*s^t)*p.2*(b*s^t)⁻¹=b*p.2*b⁻¹
    rw [←hm,unchanged_conj_pow]

theorem leading_double_relative (i j t k : ℤ) (a b c d : fQuot)
    (rel : a⁻¹*b=r^i*fy^j*r^t) (n₀ n₁ n₂ : List AK3.RestartHistory.Move) :
    basisRun n₂ (lastBlock (leadingMiddle r a b n₀ n₁) c d) ≠ (1,xY k) := by
  rw [←leadingMiddle_change_powers r a b i (-t) n₀ n₁]
  apply leading_relative_exclusion j k _ _ _ _
  rw [mul_inv_rev,zpow_neg]
  calc
    _ = (r^i)⁻¹*(a⁻¹*b)*(r^t)⁻¹ := by group
    _ = _ := by rw [rel]; group

theorem raw_double_two_xy (i j t k : ℤ) (n₀ c₁ n₁ c₂ n₂ : List Move)
    (h₀ : NOnly n₀) (hc₁ : COnly c₁) (h₁ : NOnly n₁) (hc₂ : COnly c₂) (h₂ : NOnly n₂)
    (rel : relativeFirst c₁=r^i*fy^j*r^t) :
    project (groupRun ((n₀++(c₁++n₁))++(c₂++n₂)) (evalState S))≠(1,xY k) := by
  rw [groupRun_append,cn_eval c₂ n₂ hc₂ h₂,project_basis_run,project_block]
  change basisRun (basisOf n₂)
    (lastBlock (project (rawLeadingMiddle n₀ c₁ n₁))
      (fPi (conjOf c₂).1) (fPi (conjOf c₂).2))≠(1,xY k)
  rw [raw_leading_eval n₀ c₁ n₁ h₀ hc₁ h₁]
  exact leading_double_relative i j t k _ _ _ _ rel _ _ _

theorem raw_double_two_words (i j t : ℤ) (n₀ c₁ n₁ c₂ n₂ : List Move)
    (h₀ : NOnly n₀) (hc₁ : COnly c₁) (h₁ : NOnly n₁) (hc₂ : COnly c₂) (h₂ : NOnly n₂)
    (rel : relativeFirst c₁=r^i*fy^j*r^t) :
    wordRun ((n₀++(c₁++n₁))++(c₂++n₂)) S≠E3 ∧
    wordRun ((n₀++(c₁++n₁))++(c₂++n₂)) S≠D3 := by
  apply word_exclusion
  unfold ExcludesEndpoints
  rw [image_E3,image_D3]
  exact ⟨raw_double_two_xy i j t 1 n₀ c₁ n₁ c₂ n₂ h₀ hc₁ h₁ hc₂ h₂ rel,
    raw_double_two_xy i j t (-3) n₀ c₁ n₁ c₂ n₂ h₀ hc₁ h₁ hc₂ h₂ rel⟩

theorem double_can_be_new (j l : ℤ) : r*fy^j*r≠fy^l := by
  intro eq
  have hr : height degree r=1 := by rw [AK3.WeightedExit.r_word]; decide +kernel
  have hy (n : ℤ) : height degree (fy^n)=0 := by
    unfold height
    rw [degree.map_zpow,show degree fy=1 from rfl,one_zpow]
    rfl
  have mul (g h : fQuot) : height degree (g*h)=height degree g+height degree h :=
    congrArg Multiplicative.toAdd (degree.map_mul g h)
  have h := congrArg (height degree) eq
  rw [mul,mul,hr,hy,hy] at h
  omega

end
open Lean in
run_cmd do
  for d in [``leadingMiddle_change_powers,``leading_double_relative,``raw_double_two_xy,
    ``raw_double_two_words,``double_can_be_new] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"

end AK3.YCycle
