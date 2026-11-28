import AK3LeadingNPower

namespace AK3.LeadingN
open AK3.RestartExit (rowsGroup row1_mem row2_mem basisRun lastBlock basis_closure)
open AK3.RestartHistory (Move)
noncomputable section

section Generic
variable {G : Type*} [Group G]

def height (d : G →* Multiplicative ℤ) (a : G) : ℤ := (d a).toAdd

theorem height_conj (d : G →* Multiplicative ℤ) (c a : G) :
    height d (c*a*c⁻¹)=height d a := by
  unfold height
  rw [d.map_mul,d.map_mul,d.map_inv,mul_comm (d c) (d a),mul_assoc,mul_inv_cancel,mul_one]

theorem height_power (d : G →* Multiplicative ℤ) (a : G)
    (ha : height d a=1) (e : ℤ) : height d (a^e)=e := by
  unfold height at *
  rw [d.map_zpow]
  change e • (d a).toAdd=e
  rw [ha]
  simp only [zsmul_one,Int.cast_id]

private theorem rows_le {p : G×G} {J : Subgroup G} (h1 : p.1∈J) (h2 : p.2∈J) :
    rowsGroup p≤J := by
  apply (Subgroup.closure_le _).2
  intro w hw
  rcases (show w=p.1 ∨ w=p.2 by
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hw) with rfl|rfl
  · exact h1
  · exact h2

private theorem terminal_powers (p : G×G) (a b t : G) (n : List Move)
    (h : basisRun n (lastBlock p a b)=(1,t)) :
    (∃ e : ℤ, p.1=a⁻¹*t^e*a) ∧ (∃ e : ℤ, p.2=b⁻¹*t^e*b) := by
  let q := lastBlock p a b
  have g : rowsGroup q≤Subgroup.closure {t} := by
    rw [←basis_closure n q,h]
    exact rows_le (Subgroup.closure ({t}:Set G)).one_mem
      (Subgroup.mem_closure_singleton_self t)
  obtain ⟨e,he⟩ := Subgroup.mem_closure_singleton.mp (g (row1_mem q))
  obtain ⟨j,hj⟩ := Subgroup.mem_closure_singleton.mp (g (row2_mem q))
  constructor
  · refine ⟨e,?_⟩
    change t^e=a*p.1*a⁻¹ at he
    rw [he]
    group
  · refine ⟨j,?_⟩
    change t^j=b*p.2*b⁻¹ at hj
    rw [hj]
    group

private theorem zero_if_zero_degree (d : G →* Multiplicative ℤ) (t c w : G)
    (ht : height d t=1) (hw : height d w=0) {e : ℤ}
    (he : w=c*t^e*c⁻¹) : w=1 := by
  rw [he,height_conj,height_power d t ht] at hw
  rw [he,hw,zpow_zero,mul_one,mul_inv_cancel]

theorem terminal_cyclic_of_zero (d : G →* Multiplicative ℤ)
    (p : G×G) (a b t : G) (ht : height d t=1) (n : List Move)
    (hz : height d p.1=0 ∨ height d p.2=0)
    (hh : basisRun n (lastBlock p a b)=(1,t)) :
    ∃ c : G, rowsGroup p≤Subgroup.closure {c*t*c⁻¹} := by
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := terminal_powers p a b t n hh
  have hi' : p.1=a⁻¹*t^i*(a⁻¹)⁻¹ := by simpa only [inv_inv] using hi
  have hj' : p.2=b⁻¹*t^j*(b⁻¹)⁻¹ := by simpa only [inv_inv] using hj
  have powered (c : G) (e : ℤ) : c*t^e*c⁻¹∈Subgroup.closure {c*t*c⁻¹} := by
    apply Subgroup.mem_closure_singleton.mpr
    exact ⟨e,(map_zpow (MulAut.conj c).toMonoidHom t e).symm⟩
  rcases hz with hz|hz
  · refine ⟨b⁻¹,rows_le ?_ (hj' ▸ powered b⁻¹ j)⟩
    rw [zero_if_zero_degree d t a⁻¹ p.1 ht hz hi']
    exact (Subgroup.closure _).one_mem
  · refine ⟨a⁻¹,rows_le (hi' ▸ powered a⁻¹ i) ?_⟩
    rw [zero_if_zero_degree d t b⁻¹ p.2 ht hz hj']
    exact (Subgroup.closure _).one_mem

def leadingMiddle (s : G) (a b : G) (n₀ n₁ : List Move) : G×G :=
  basisRun n₁ (lastBlock (basisRun n₀ (1,s)) a b)

/-- Generic two-block rule: neither Nielsen list before the last block is
restricted except via the indicated degree-zero test at the middle pair. -/
theorem leading_two_exclusion (d : G →* Multiplicative ℤ) (s t : G)
    (hs : height d s=1) (ht : height d t=1)
    (separate : ∀ e : ℤ, e≠0 → ∀ c : G, s^e≠c*t^e*c⁻¹)
    (a b c e : G) (n₀ n₁ n₂ : List Move)
    (hz : height d (leadingMiddle s a b n₀ n₁).1=0 ∨
          height d (leadingMiddle s a b n₀ n₁).2=0) :
    basisRun n₂ (lastBlock (leadingMiddle s a b n₀ n₁) c e) ≠ (1,t) := by
  intro hit
  obtain ⟨w,h⟩ := terminal_cyclic_of_zero d _ c e t ht n₂ hz hit
  let p := basisRun n₀ ((1:G),s)
  have first : rowsGroup p≤Subgroup.closure {s} := by
    unfold p
    rw [basis_closure]
    exact rows_le (Subgroup.closure ({s}:Set G)).one_mem (Subgroup.mem_closure_singleton_self s)
  obtain ⟨m,hm⟩ := Subgroup.mem_closure_singleton.mp (first (row1_mem p))
  obtain ⟨n,hn⟩ := Subgroup.mem_closure_singleton.mp (first (row2_mem p))
  change rowsGroup (basisRun n₁ (lastBlock p a b))≤_ at h
  rw [basis_closure] at h
  have zero (r c₀ : G) (q : ℤ) (hq : s^q=r)
      (mem : c₀*r*c₀⁻¹∈Subgroup.closure {w*t*w⁻¹}) : q=0 := by
    obtain ⟨p,hp⟩ := Subgroup.mem_closure_singleton.mp mem
    have mapped : (w*t*w⁻¹)^p=w*t^p*w⁻¹ :=
      (map_zpow (MulAut.conj w).toMonoidHom t p).symm
    rw [mapped,←hq] at hp
    have deg := congrArg (height d) hp
    rw [height_conj,height_conj,height_power d t ht,height_power d s hs] at deg
    by_contra nz
    apply separate q nz (c₀⁻¹*w)
    rw [deg] at hp
    calc
      _ = c₀⁻¹*(c₀*s^q*c₀⁻¹)*c₀ := by group
      _ = _ := by rw [←hp]; group
  have m0 : m=0 := zero p.1 a m hm (h (row1_mem (lastBlock p a b)))
  have n0 : n=0 := zero p.2 b n hn (h (row2_mem (lastBlock p a b)))
  rw [m0,zpow_zero] at hm
  rw [n0,zpow_zero] at hn
  have p1 : p=(1,1) := Prod.ext hm.symm hn.symm
  have member : s∈rowsGroup p := by
    unfold p
    rw [basis_closure]
    exact row2_mem (1,s)
  rw [p1] at member
  change s∈Subgroup.closure ({1,1}:Set G) at member
  rw [Set.pair_eq_singleton,Subgroup.closure_singleton_one] at member
  have s1:=Subgroup.mem_bot.mp member
  rw [s1] at hs
  unfold height at hs
  rw [d.map_one] at hs
  exact (by decide : (1:Multiplicative ℤ).toAdd≠1) hs

end Generic
end
open Lean in
run_cmd do
  for d in [``height_conj,``height_power,``terminal_cyclic_of_zero,``leading_two_exclusion] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.LeadingN
