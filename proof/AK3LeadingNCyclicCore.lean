import AK3LeadingNRaw

namespace AK3.LeadingN
open AK3.RestartExit (rowsGroup row1_mem row2_mem basisRun lastBlock basis_closure before_last_pullback)
open AK3.RestartHistory (Move)
noncomputable section

variable {G : Type*} [Group G]

def InOneCyclic (p : G×G) : Prop := ∃ g : G, rowsGroup p≤Subgroup.closure {g}

theorem cyclic_of_rows {p : G×G} (g : G)
    (h1 : p.1∈Subgroup.closure {g}) (h2 : p.2∈Subgroup.closure {g}) : InOneCyclic p := by
  refine ⟨g,(Subgroup.closure_le _).2 ?_⟩
  intro x hx
  rcases (show x=p.1 ∨ x=p.2 by
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hx) with rfl|rfl
  · exact h1
  · exact h2

theorem cyclic_of_powers {p : G×G} (g : G) (a b : ℤ) (h1 : p.1=g^a) (h2 : p.2=g^b) :
    InOneCyclic p := by
  apply cyclic_of_rows g
  · exact Subgroup.mem_closure_singleton.mpr ⟨a,h1.symm⟩
  · exact Subgroup.mem_closure_singleton.mpr ⟨b,h2.symm⟩

private theorem height_one_nontrivial (d : G →* Multiplicative ℤ) (w : G)
    (h : height d w=1) : w≠1 := by
  intro e
  rw [e] at h
  unfold height at h
  rw [d.map_one] at h
  exact (by decide : (1:Multiplicative ℤ).toAdd≠1) h

private theorem one_seed_row (s : G) (hs : s≠1) (n : List Move) :
    ∃ w : G, (w=(basisRun n (1,s)).1 ∨ w=(basisRun n (1,s)).2) ∧
      ∃ e : ℤ, e≠0 ∧ s^e=w := by
  let p := basisRun n ((1:G),s)
  have sub : rowsGroup p≤Subgroup.closure {s} := by
    unfold p
    rw [basis_closure]
    apply (Subgroup.closure_le _).2
    intro w hw
    rcases (show w=1 ∨ w=s by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hw)
      with h|h
    · rw [h]; exact (Subgroup.closure ({s}:Set G)).one_mem
    · rw [h]; exact Subgroup.mem_closure_singleton_self s
  obtain ⟨a,ha⟩ := Subgroup.mem_closure_singleton.mp (sub (row1_mem p))
  obtain ⟨b,hb⟩ := Subgroup.mem_closure_singleton.mp (sub (row2_mem p))
  by_cases a0 : a=0
  · by_cases b0 : b=0
    · rw [a0,zpow_zero] at ha
      rw [b0,zpow_zero] at hb
      have e : p=(1,1) := Prod.ext ha.symm hb.symm
      have mem : s∈rowsGroup p := by
        unfold p
        rw [basis_closure]
        exact row2_mem (1,s)
      rw [e] at mem
      change s∈Subgroup.closure ({1,1}:Set G) at mem
      rw [Set.pair_eq_singleton,Subgroup.closure_singleton_one] at mem
      exact False.elim (hs (Subgroup.mem_bot.mp mem))
    · exact ⟨p.2,Or.inr rfl,b,b0,hb⟩
  · exact ⟨p.1,Or.inl rfl,a,a0,ha⟩

private theorem first_c_has_seed_power (s : G) (hs : s≠1) (a b : G) (n₀ n₁ : List Move) :
    ∃ (c : G) (e : ℤ), e≠0 ∧ c*s^e*c⁻¹ ∈ rowsGroup (leadingMiddle s a b n₀ n₁) := by
  obtain ⟨w, h, e, he, hw⟩ := one_seed_row s hs n₀
  unfold leadingMiddle
  rw [basis_closure]
  rcases h with h|h
  · refine ⟨a,e,he,?_⟩
    rw [hw,h]
    exact row1_mem (lastBlock (basisRun n₀ (1,s)) a b)
  · refine ⟨b,e,he,?_⟩
    rw [hw,h]
    exact row2_mem (lastBlock (basisRun n₀ (1,s)) a b)

private theorem pow_conj (x g : G) (n : ℤ) :
    (g*x*g⁻¹)^n=g*x^n*g⁻¹ := (map_zpow (MulAut.conj g).toMonoidHom x n).symm

/-- At the boundary before C2 the entire row group is contained in a cyclic
subgroup. Neither of the two actual row heights need vanish. -/
theorem leading_two_cyclic (d : G →* Multiplicative ℤ) (s t : G)
    (hs : height d s=1) (ht : height d t=1)
    (sep : ∀ e : ℤ, e≠0 → ∀ c : G, s^e≠c*t^e*c⁻¹)
    (a b c f : G) (n₀ n₁ n₂ : List Move)
    (hc : InOneCyclic (leadingMiddle s a b n₀ n₁)) :
    basisRun n₂ (lastBlock (leadingMiddle s a b n₀ n₁) c f)≠(1,t) := by
  intro hit
  let p := leadingMiddle s a b n₀ n₁
  obtain ⟨g,hg⟩ := hc
  obtain ⟨u,A,hA,memA⟩ := first_c_has_seed_power s (height_one_nontrivial d s hs) a b n₀ n₁
  obtain ⟨i,hi⟩ := Subgroup.mem_closure_singleton.mp (hg memA)
  have targetIn : ∃ (v:G) (B:ℤ), B≠0 ∧ v*t^B*v⁻¹ ∈ rowsGroup p := by
    obtain ⟨e,he,h⟩|⟨e,he,h⟩ :=
      before_last_pullback p c f t (height_one_nontrivial d t ht) n₂ hit
    · refine ⟨c⁻¹,e,he,?_⟩
      rw [inv_inv,←h]
      exact row1_mem p
    · refine ⟨f⁻¹,e,he,?_⟩
      rw [inv_inv,←h]
      exact row2_mem p
  obtain ⟨v,B,hB,memB⟩ := targetIn
  obtain ⟨j,hj⟩ := Subgroup.mem_closure_singleton.mp (hg memB)
  have jnz : j≠0 := by
    intro j0
    rw [j0,zpow_zero] at hj
    have deg := congrArg (height d) hj
    rw [height_conj,height_power d t ht] at deg
    unfold height at deg
    rw [d.map_one] at deg
    exact hB deg.symm
  have lhs : (g^i)^j=u*s^(A*j)*u⁻¹ := by rw [hi,pow_conj,←zpow_mul]
  have rhs : (g^j)^i=v*t^(B*i)*v⁻¹ := by rw [hj,pow_conj,←zpow_mul]
  have eq : u*s^(A*j)*u⁻¹=v*t^(B*i)*v⁻¹ := by
    rw [←lhs,←rhs,←zpow_mul,←zpow_mul,mul_comm i j]
  have heights := congrArg (height d) eq
  rw [height_conj,height_conj,height_power d s hs,height_power d t ht] at heights
  rw [←heights] at eq
  apply sep (A*j) (mul_ne_zero hA jnz) (u⁻¹*v)
  calc
    _ = u⁻¹*(u*s^(A*j)*u⁻¹)*u := by group
    _ = _ := by rw [eq]; group

end
open Lean in
run_cmd do
  for d in [``cyclic_of_rows,``cyclic_of_powers,``leading_two_cyclic] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.LeadingN
