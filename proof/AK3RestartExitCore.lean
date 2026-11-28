import AK3RestartAllLiteral

namespace AK3.RestartExit
open Verify.AtomicSemantics Verify.ReducedWords
open AK3.Class31Orbit (fQuot fPi fNormal fx fy)
open AK3.Class31Entry (f)
open AK3.RestartHistory
open AK3.RestartFreeY (pinchInv)
noncomputable section

def D3 : WordState := (AK3.Class31Route.E3.1,[xLetter,YLetter,YLetter,YLetter])

def project (p : GroupState) : fQuot×fQuot := (fPi p.1,fPi p.2)

abbrev xY (j : ℤ) : fQuot := fx*fy^j

private theorem first_killed : fPi f=1 := (QuotientGroup.eq_one_iff f).2
  (Subgroup.subset_normalClosure (Set.mem_singleton f))

theorem image_E3 : project (evalState AK3.Class31Route.E3)=(1,xY 1) := by
  apply Prod.ext
  · change fPi f=1
    exact first_killed
  · have r : (evalState AK3.Class31Route.E3).2 =
        Verify.x*Verify.x*Verify.y^(-4:ℤ)*Verify.x⁻¹*Verify.y^(4:ℤ) := by decide +kernel
    change fPi (evalState AK3.Class31Route.E3).2=xY 1
    rw [r,map_mul,map_mul,map_mul,map_mul,map_inv,map_zpow,map_zpow]
    change fx*fx*fy^(-4:ℤ)*fx⁻¹*fy^(4:ℤ)=xY 1
    calc
      _ = fx * (fx*fy^(-4:ℤ)*fx⁻¹) * fy^(4:ℤ) := by group
      _ = _ := by rw [show fx*fy^(-4:ℤ)*fx⁻¹=fy^(-3:ℤ) from (by simpa only [mul_neg,mul_one] using pinchInv (-1))]; unfold xY; group

theorem image_D3 : project (evalState D3)=(1,xY (-3)) := by
  apply Prod.ext
  · change fPi f=1
    exact first_killed
  · have r : (evalState D3).2 = Verify.x*Verify.y^(-3:ℤ) := by decide +kernel
    change fPi (evalState D3).2=xY (-3)
    rw [r,map_mul,map_zpow]
    rfl

private def degreeF : Verify.F →* Multiplicative ℤ :=
  FreeGroup.lift (fun j : Fin 2 => Multiplicative.ofAdd (if j=0 then 1 else 0))

private theorem degreeF_kills : fNormal ≤ degreeF.ker := by
  apply Subgroup.normalClosure_le_normal
  intro g h
  obtain rfl : g=f := Set.mem_singleton_iff.mp h
  apply MonoidHom.mem_ker.mpr
  unfold degreeF f evalState
  rw [FreeGroup.lift_mk]
  rfl

def degree : fQuot →* Multiplicative ℤ := QuotientGroup.lift fNormal degreeF degreeF_kills

theorem degree_word (w : Verify.F) : (degree (fPi w)).toAdd = (expPair w).1 := rfl

theorem degree_xy (k : ℤ) : degree (xY k)=Multiplicative.ofAdd 1 := by
  unfold xY
  rw [map_mul,map_zpow]
  change (Multiplicative.ofAdd 1 : Multiplicative ℤ) * (Multiplicative.ofAdd 0)^k=_
  change (Multiplicative.ofAdd 1 : Multiplicative ℤ) * 1^k=_
  rw [one_zpow,mul_one]

theorem xy_ne_one (k : ℤ) : xY k ≠ 1 := by
  intro h
  have e := degree_xy k
  rw [h,map_one] at e
  exact (show (1 : Multiplicative ℤ) ≠ Multiplicative.ofAdd 1 by decide) e

section Generic
variable {G : Type*} [Group G]

def rowsGroup (p : G×G) : Subgroup G := Subgroup.closure {p.1,p.2}

def basisStep (m : AK3.RestartHistory.Move) (p : G×G) : G×G :=
  match m with
  | .leftInv => (p.1⁻¹,p.2)
  | .rightInv => (p.1,p.2⁻¹)
  | .leftRight => (p.1*p.2,p.2)
  | .rightLeft => (p.1,p.2*p.1)
  | .leftDiv => (p.1*p.2⁻¹,p.2)
  | .rightDiv => (p.1,p.2*p.1⁻¹)
  | .swap => (p.2,p.1)

private def back : AK3.RestartHistory.Move → AK3.RestartHistory.Move
  | .leftInv => .leftInv
  | .rightInv => .rightInv
  | .leftRight => .leftDiv
  | .rightLeft => .rightDiv
  | .leftDiv => .leftRight
  | .rightDiv => .rightLeft
  | .swap => .swap

private theorem step_back (m : AK3.RestartHistory.Move) (p : G×G) :
    basisStep (back m) (basisStep m p)=p := by
  rcases p with ⟨a,b⟩
  cases m <;> (apply Prod.ext <;> simp only [back,basisStep]; try group)

theorem row1_mem (p : G×G) : p.1∈rowsGroup p :=
  Subgroup.subset_closure (Set.mem_insert _ _)

theorem row2_mem (p : G×G) : p.2∈rowsGroup p :=
  Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))

private theorem basis_le (m : AK3.RestartHistory.Move) (p : G×G) :
    rowsGroup (basisStep m p) ≤ rowsGroup p := by
  apply (Subgroup.closure_le _).2
  intro a ha
  have m1:=row1_mem p
  have m2:=row2_mem p
  have h : (basisStep m p).1 ∈ rowsGroup p ∧ (basisStep m p).2 ∈ rowsGroup p := by
    cases m
    · exact ⟨(rowsGroup p).inv_mem m1,m2⟩
    · exact ⟨m1,(rowsGroup p).inv_mem m2⟩
    · exact ⟨(rowsGroup p).mul_mem m1 m2,m2⟩
    · exact ⟨m1,(rowsGroup p).mul_mem m2 m1⟩
    · exact ⟨(rowsGroup p).mul_mem m1 ((rowsGroup p).inv_mem m2),m2⟩
    · exact ⟨m1,(rowsGroup p).mul_mem m2 ((rowsGroup p).inv_mem m1)⟩
    · exact ⟨m2,m1⟩
  rcases (show a=(basisStep m p).1 ∨ a=(basisStep m p).2 by
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using ha) with rfl|rfl
  · exact h.1
  · exact h.2

def basisRun : List AK3.RestartHistory.Move → G×G → G×G
  | [], p => p
  | m::ms, p => basisRun ms (basisStep m p)

theorem basis_closure (ms : List AK3.RestartHistory.Move) (p : G×G) :
    rowsGroup (basisRun ms p)=rowsGroup p := by
  induction ms generalizing p with
  | nil => rfl
  | cons m ms ih =>
    change rowsGroup (basisRun ms (basisStep m p))=rowsGroup p
    rw [ih]
    apply le_antisymm (basis_le m p)
    have h := basis_le (back m) (basisStep m p)
    rwa [step_back] at h

def lastBlock (p : G×G) (a b : G) : G×G :=
  (a*p.1*a⁻¹,b*p.2*b⁻¹)

/-- Undo the final Nielsen suffix (including swaps) and the separate last
conjugations. At least one pre-block row is an ambient conjugate of a nonzero
power of the endpoint generator. No latest-block membership assumption. -/
theorem before_last_pullback (p : G×G) (a b z : G)
    (hz : z ≠ 1) (ns : List AK3.RestartHistory.Move)
    (h : basisRun ns (lastBlock p a b)=(1,z)) :
    (∃ e : ℤ, e≠0 ∧ p.1=a⁻¹*z^e*a) ∨ (∃ e : ℤ, e≠0 ∧ p.2=b⁻¹*z^e*b) := by
  let q := lastBlock p a b
  have H : rowsGroup q=Subgroup.closure {z} := by
    rw [←basis_closure ns q,h]
    apply le_antisymm
    · apply (Subgroup.closure_le _).2
      intro v hv
      rcases (show v=1 ∨ v=z by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hv)
        with h1|h2
      · rw [h1]
        exact (Subgroup.closure ({z}:Set G)).one_mem
      · rw [h2]
        exact Subgroup.mem_closure_singleton_self z
    · apply (Subgroup.closure_le _).2
      exact Set.singleton_subset_iff.mpr (row2_mem (1,z))
  have m1 := row1_mem q
  have m2 := row2_mem q
  rw [H] at m1 m2
  obtain ⟨i,hi⟩ := Subgroup.mem_closure_singleton.mp m1
  obtain ⟨j,hj⟩ := Subgroup.mem_closure_singleton.mp m2
  have raw1 : p.1=a⁻¹*z^i*a := by
    change z^i=a*p.1*a⁻¹ at hi
    rw [hi]
    group
  have raw2 : p.2=b⁻¹*z^j*b := by
    change z^j=b*p.2*b⁻¹ at hj
    rw [hj]
    group
  by_cases nz : i=0
  · by_cases nz' : j=0
    · have h1 : q.1=1 := by rw [←hi,nz,zpow_zero]
      have h2 : q.2=1 := by rw [←hj,nz',zpow_zero]
      have q1 : q=(1,1) := Prod.ext h1 h2
      have hold : z∈rowsGroup q := H ▸ Subgroup.mem_closure_singleton_self z
      rw [q1] at hold
      change z∈Subgroup.closure ({1,1}:Set G) at hold
      rw [Set.pair_eq_singleton,Subgroup.closure_singleton_one] at hold
      exact False.elim (hz (Subgroup.mem_bot.mp hold))
    · exact Or.inr ⟨j,nz',raw2⟩
  · exact Or.inl ⟨i,nz,raw1⟩
end Generic

end
open Lean in
run_cmd do
  for d in [``image_E3,``image_D3,``degree_word,``degree_xy,``basis_closure,``before_last_pullback] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartExit
