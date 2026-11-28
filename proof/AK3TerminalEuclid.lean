import AK3RawCNRoutes

namespace AK3.Terminal
open AK3.RestartExit (basisRun basisStep)
open AK3.RawCN (NOnly basisOf toBasis)
open Verify.AtomicSemantics (Move moveId)
noncomputable section

private theorem only_cons (m : Move) (t : List Move) (hm : moveId m<6) (ht : NOnly t) :
    NOnly (m::t) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl|hx
  · exact hm
  · exact ht x hx

theorem only_append (a b : List Move) (ha : NOnly a) (hb : NOnly b) : NOnly (a++b) := by
  intro m hm
  rcases List.mem_append.mp hm with hm|hm
  · exact ha m hm
  · exact hb m hm

private theorem basis_append (a b : List AK3.RestartHistory.Move) {G : Type*} [Group G] (p : G×G) :
    basisRun (a++b) p=basisRun b (basisRun a p) := by
  induction a generalizing p with
  | nil => rfl
  | cons m t ih => exact ih _

theorem six_append (a b : List Move) {G : Type*} [Group G] (p : G×G) :
    basisRun (basisOf (a++b)) p=basisRun (basisOf b) (basisRun (basisOf a) p) := by
  unfold basisOf
  rw [List.filterMap_append,basis_append]

private theorem cast_sub_pow {G : Type*} [Group G] (z : G) (m n : ℕ) (h : n≤m) :
    z^(m:ℤ)*(z^(n:ℤ))⁻¹=z^((m-n:ℕ):ℤ) := by
  rw [←zpow_neg,←zpow_add,Int.ofNat_sub h]
  rfl

/-- Subtractive Euclid uses only raw right-divide IDs 3 and 5, and
at the bottom the two real Nielsen operations 4,3 if needed. -/
theorem nat_trace {G : Type*} [Group G] (z : G) (m n : ℕ) (h : m.gcd n=1) :
    ∃ ns : List Move, NOnly ns ∧ basisRun (basisOf ns) (z^(m:ℤ),z^(n:ℤ))=(1,z) := by
  by_cases hm : m=0
  · subst m
    simp only [Nat.gcd_zero_left] at h
    subst n
    exact ⟨[],by simp [NOnly],by simp [basisOf,basisRun]⟩
  by_cases hn : n=0
  · subst n
    simp only [Nat.gcd_zero_right] at h
    subst m
    refine ⟨[.m4,.m3],only_cons _ _ (by decide) (only_cons _ _ (by decide) (by simp [NOnly])),?_⟩
    simp [basisOf,toBasis,basisRun,basisStep]
  by_cases hle : n≤m
  · have h' : (m-n).gcd n=1 := (Nat.gcd_sub_self_left hle).trans h
    obtain ⟨ns,hs,hq⟩ := nat_trace z (m-n) n h'
    refine ⟨.m3::ns,only_cons _ _ (by decide) hs,?_⟩
    change basisRun (basisOf ns) (z^(m:ℤ)*(z^(n:ℤ))⁻¹,z^(n:ℤ))=(1,z)
    rw [cast_sub_pow _ _ _ hle]
    exact hq
  · have hm' : m≤n := by omega
    have h' : m.gcd (n-m)=1 := (Nat.gcd_sub_self_right hm').trans h
    obtain ⟨ns,hs,hq⟩ := nat_trace z m (n-m) h'
    refine ⟨.m5::ns,only_cons _ _ (by decide) hs,?_⟩
    change basisRun (basisOf ns) (z^(m:ℤ),z^(n:ℤ)*(z^(m:ℤ))⁻¹)=(1,z)
    rw [cast_sub_pow _ _ _ hm']
    exact hq
termination_by m+n
decreasing_by all_goals omega

private def signFix (a b : ℤ) : List Move :=
  (if a<0 then [.m0] else []) ++ (if b<0 then [.m1] else [])

private theorem signOnly (a b : ℤ) : NOnly (signFix a b) := by
  unfold signFix
  apply only_append <;> split <;> simp [NOnly,moveId]

private theorem negate_if (a : ℤ) :
    (if a<0 then -a else a)=(a.natAbs:ℤ) := by
  cases a <;> simp

private theorem sign_eval {G : Type*} [Group G] (z : G) (a b : ℤ) :
    basisRun (basisOf (signFix a b)) (z^a,z^b)=(z^(a.natAbs:ℤ),z^(b.natAbs:ℤ)) := by
  have ha := negate_if a
  have hb := negate_if b
  unfold signFix
  by_cases h₁ : a<0 <;> by_cases h₂ : b<0 <;>
    simp [h₁,h₂,basisOf,toBasis,basisRun,basisStep] at ha hb ⊢ <;>
    rw [←ha,←hb] <;> simp

theorem signed_trace {G : Type*} [Group G] (z : G) (a b : ℤ) (h : a.natAbs.gcd b.natAbs=1) :
    ∃ ns : List Move, NOnly ns ∧ basisRun (basisOf ns) (z^a,z^b)=(1,z) := by
  obtain ⟨ns,hn,he⟩ := nat_trace z a.natAbs b.natAbs h
  refine ⟨signFix a b++ns,only_append _ _ (signOnly a b) hn,?_⟩
  rw [six_append,sign_eval,he]

end
open Lean in
run_cmd do
  for d in [``six_append,``nat_trace,``signed_trace] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"

end AK3.Terminal
