import AK3YBoundaryDouble

namespace AK3.PhaseThree
open AK3.LeadingN (leadingMiddle)
open AK3.RestartExit (rowsGroup row1_mem row2_mem basisRun lastBlock basis_closure before_last_pullback)
noncomputable section

variable {G : Type*} [Group G]

def gauge (J : Subgroup G) (a : G) : Subgroup G := J.comap (MulAut.conj a⁻¹).toMonoidHom

def movedBy (a c d : G) : G := (c*a)⁻¹*(d*a)

private theorem pair_le {p : G×G} {J : Subgroup G} (h1 : p.1∈J) (h2 : p.2∈J) :
    rowsGroup p≤J := by
  apply (Subgroup.closure_le _).2
  intro x hx
  rcases (show x=p.1 ∨ x=p.2 by
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hx) with rfl|rfl
  · exact h1
  · exact h2

/-- Pull the first independent conjugation and arbitrary mixing into the
common first-row gauge. Works for any subgroup containing both seeds. -/
theorem starts_inside (J : Subgroup G) (s a b δ : G) (hs : s∈J) (ht : δ*s*δ⁻¹∈J)
    (hδ : a⁻¹*b=δ) (n₀ n₁ : List AK3.RestartHistory.Move) :
    rowsGroup (leadingMiddle s a b n₀ n₁)≤gauge J a := by
  let p := basisRun n₀ ((1:G),s)
  have sub : rowsGroup p≤Subgroup.closure ({s}:Set G) := by
    unfold p
    rw [basis_closure]
    exact pair_le (Subgroup.closure ({s}:Set G)).one_mem (Subgroup.mem_closure_singleton_self _)
  obtain ⟨i,hi⟩ := Subgroup.mem_closure_singleton.mp (sub (row1_mem p))
  obtain ⟨t,ht'⟩ := Subgroup.mem_closure_singleton.mp (sub (row2_mem p))
  have br : b=a*δ := by rw [←hδ,mul_inv_cancel_left]
  unfold leadingMiddle
  rw [basis_closure]
  apply pair_le
  · change a⁻¹*(a*p.1*a⁻¹)*(a⁻¹)⁻¹∈J
    have h : a⁻¹*(a*p.1*a⁻¹)*(a⁻¹)⁻¹=p.1 := by group
    rw [h,←hi]
    exact J.zpow_mem hs i
  · change a⁻¹*(b*p.2*b⁻¹)*(a⁻¹)⁻¹∈J
    have h : a⁻¹*(b*p.2*b⁻¹)*(a⁻¹)⁻¹=δ*p.2*δ⁻¹ := by rw [br]; group
    rw [h,←ht']
    have e : δ*s^t*δ⁻¹=(δ*s*δ⁻¹)^t := map_zpow (MulAut.conj δ).toMonoidHom s t
    rw [e]
    exact J.zpow_mem ht t

/-- The second relative difference in the OLD gauge need only return the
actually moved right row to H. The new common gauge is c*a, not c or a. -/
def Returns (J : Subgroup G) (a c d : G) (p : G×G) : Prop :=
  let m := movedBy a c d
  m*(a⁻¹*p.2*a)*m⁻¹∈J

theorem keeps_inside (J : Subgroup G) (p : G×G) (a c d : G)
    (inside : rowsGroup p≤gauge J a) (moved : Returns J a c d p)
    (ns : List AK3.RestartHistory.Move) :
    rowsGroup (basisRun ns (lastBlock p c d))≤gauge J (c*a) := by
  rw [basis_closure]
  apply pair_le
  · have own := inside (row1_mem p)
    change a⁻¹*p.1*(a⁻¹)⁻¹∈J at own
    change (c*a)⁻¹*(c*p.1*c⁻¹)*((c*a)⁻¹)⁻¹∈J
    have e : (c*a)⁻¹*(c*p.1*c⁻¹)*((c*a)⁻¹)⁻¹=a⁻¹*p.1*(a⁻¹)⁻¹ := by group
    rwa [e]
  · change (c*a)⁻¹*(d*p.2*d⁻¹)*((c*a)⁻¹)⁻¹∈J
    have e : (c*a)⁻¹*(d*p.2*d⁻¹)*((c*a)⁻¹)⁻¹ =
      movedBy a c d*(a⁻¹*p.2*a)*(movedBy a c d)⁻¹ := by unfold movedBy; group
    rw [e]
    exact moved

theorem normalizes_returns (J : Subgroup G) (p : G×G) (a c d : G)
    (inside : rowsGroup p≤gauge J a) (h : movedBy a c d∈Subgroup.normalizer J) :
    Returns J a c d p := by
  apply (Subgroup.mem_normalizer_iff.mp h _).mp
  have own := inside (row2_mem p)
  change a⁻¹*p.2*(a⁻¹)⁻¹∈J at own
  rwa [inv_inv] at own

theorem subgroup_returns (J : Subgroup G) (p : G×G) (a c d : G)
    (inside : rowsGroup p≤gauge J a) (h : movedBy a c d∈J) :
    Returns J a c d p :=
  normalizes_returns J p a c d inside (J.le_normalizer h)

/-- No terminal membership restriction is made on the last two conjugators. -/
theorem excludes_inside (J : Subgroup G) (p : G×G) (a c d z : G) (hz : z≠1)
    (inside : rowsGroup p≤gauge J a)
    (sep : ∀ (e : ℤ), e≠0 → ∀ w : G, w*z^e*w⁻¹∉J)
    (ns : List AK3.RestartHistory.Move) :
    basisRun ns (lastBlock p c d)≠(1,z) := by
  intro hit
  have ruled (u v : G) (e : ℤ) (he : e≠0) (h : u=v⁻¹*z^e*v)
      (hm : u∈rowsGroup p) : False := by
    have h' := inside hm
    change a⁻¹*u*(a⁻¹)⁻¹∈J at h'
    rw [h] at h'
    have same : a⁻¹*(v⁻¹*z^e*v)*(a⁻¹)⁻¹=(a⁻¹*v⁻¹)*z^e*(a⁻¹*v⁻¹)⁻¹ := by group
    rw [same] at h'
    exact sep e he _ h'
  obtain ⟨e,he,h⟩|⟨e,he,h⟩ := before_last_pullback p c d z hz ns hit
  · exact ruled p.1 c e he h (row1_mem p)
  · exact ruled p.2 d e he h (row2_mem p)

end
open Lean in
run_cmd do
  for d in [``starts_inside,``keeps_inside,``normalizes_returns,``subgroup_returns,``excludes_inside] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"

end AK3.PhaseThree
