import AK3TerminalPrepEnd

namespace AK3.Terminal.Frontier
open AK3.Class31Orbit (fQuot fx)
open AK3.LeadingN (height height_conj height_power)
open AK3.RestartExit (degree rowsGroup row1_mem row2_mem basis_closure)
open AK3.WeightedExit.BrittonSpelling (Segment eval cyclicOK)
open AK3.WeightedExit.HNNBinding (cyclic_power_compare xySpelling xy_cyclic)
open AK3.Terminal.Normalize (terminalB rowsB_exact)
open AK3.RawCN (NOnly)
open Verify.AtomicSemantics (WordState Move wordRun evalState)

noncomputable section

structure WideCyclic (g : fQuot) : Prop where
  height_one : height degree g=1
  spell : ∃ c : fQuot, ∃ s : List Segment,
    g=c*eval s*c⁻¹ ∧ cyclicOK s=true ∧ s.length≠1

theorem no_good_power {g : fQuot} (w : WideCyclic g) (e : ℤ) (h : e≠0) :
    ¬ RowGood degree fx (g^e) := by
  rintro ⟨d,hit⟩
  have ht : height degree (g^e)=e := height_power degree g w.height_one e
  rw [ht] at hit
  obtain ⟨c,s,hg,hs,hl⟩ := w.spell
  have gpow : g^e=c*(eval s)^e*c⁻¹ := by
    rw [hg]
    exact (map_zpow (MulAut.conj c).toMonoidHom (eval s) e).symm
  have hx : eval (xySpelling 0)=fx := by
    rw [(xy_cyclic 0).2]
    simp [AK3.RestartExit.xY]
  have eq : (eval s)^e=(c⁻¹*d)*(eval (xySpelling 0))^e*(c⁻¹*d)⁻¹ := by
    rw [hx]
    calc
      _ = c⁻¹*(g^e)*c := by rw [gpow]; group
      _ = _ := by rw [hit]; group
  exact hl (cyclic_power_compare s (xySpelling 0) hs (xy_cyclic 0).1 e h _ eq)

theorem group_le_cyclic {p : fQuot×fQuot} (g : fQuot) (e d : ℤ)
    (a : p.1=g^e) (b : p.2=g^d) :
    rowsGroup p≤Subgroup.closure {g} := by
  apply (Subgroup.closure_le _).2
  intro q hq
  have h : q=p.1 ∨ q=p.2 := by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hq
  rcases h with rfl|rfl
  · rw [a]
    exact (Subgroup.closure ({g}:Set fQuot)).zpow_mem (Subgroup.mem_closure_singleton_self _) _
  · rw [b]
    exact (Subgroup.closure ({g}:Set fQuot)).zpow_mem (Subgroup.mem_closure_singleton_self _) _

theorem cyclic_gate (p : WordState) (g : fQuot) (h : WideCyclic g)
    (inside : rowsGroup (AK3.RestartExit.project (evalState p))≤Subgroup.closure {g})
    (ns : List Move) (hn : NOnly ns) :
    terminalB (wordRun ns p)=false := by
  by_contra nh
  have good : terminalB (wordRun ns p)=true := by
    cases hh : terminalB (wordRun ns p) <;> simp_all
  let z := AK3.RestartExit.project (evalState (wordRun ns p))
  have inside₂ : rowsGroup z≤Subgroup.closure {g} := by
    dsimp only [z]
    rw [nielsen_project _ _ hn,basis_closure]
    exact inside
  obtain ⟨a,ha⟩ := Subgroup.mem_closure_singleton.mp (inside₂ (row1_mem z))
  obtain ⟨b,hb⟩ := Subgroup.mem_closure_singleton.mp (inside₂ (row2_mem z))
  have hrows := (rowsB_exact _).1 good
  change CoprimeRows degree z ∧ RowGood degree fx z.1 ∧ RowGood degree fx z.2 at hrows
  have h₁ : a=0 := by
    by_contra hnon
    exact no_good_power h a hnon (ha ▸ hrows.2.1)
  have h₂ : b=0 := by
    by_contra hnon
    exact no_good_power h b hnon (hb ▸ hrows.2.2)
  have gc := hrows.1
  unfold CoprimeRows at gc
  rw [←ha,←hb,h₁,h₂,zpow_zero] at gc
  change Nat.gcd 0 0=1 at gc
  contradiction

end
open Lean in
run_cmd do
  for d in [``no_good_power,``group_le_cyclic,``cyclic_gate] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"

end AK3.Terminal.Frontier
