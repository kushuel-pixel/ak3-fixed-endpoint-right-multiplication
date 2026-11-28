import AK3SSevenCommonFinal

namespace AK3.SSeven
open FreeGroup

/-- Presentation on the two abstract generators of the seven-relator
quotient, not the original x/y of the ambient comparison. -/
def qfRelations : Set Verify.F :=
  {g | g=Verify.x^5 ∨ g=Verify.y^5 ∨
    ∃ i : Sheet, g=evaluate Verify.x Verify.y (relator i)}

def qfNorm : Subgroup Verify.F := Subgroup.normalClosure qfRelations
instance qfNormal : qfNorm.Normal := by unfold qfNorm; infer_instance

abbrev Qf := Verify.F ⧸ qfNorm

def qfMap : Verify.F →* Qf := QuotientGroup.mk' qfNorm

def yQ : Qf := qfMap Verify.x
def uQ : Qf := qfMap Verify.y

theorem kills_qf_relation {g : Verify.F} (h : g∈qfRelations) : qfMap g=1 :=
  (QuotientGroup.eq_one_iff g).mpr (Subgroup.subset_normalClosure h)

theorem yQ5 : yQ^5=1 := by
  rw [yQ,←_root_.map_pow]
  exact kills_qf_relation (.inl rfl)

theorem uQ5 : uQ^5=1 := by
  rw [uQ,←_root_.map_pow]
  exact kills_qf_relation (.inr (.inl rfl))

theorem map_evaluate {G H : Type} [Group G] [Group H]
    (T : G→*H) (y u : G) (w : Tape) :
    T (evaluate y u w)=evaluate (T y) (T u) w := by
  induction w with
  | nil => simp [evaluate]
  | cons a w ih =>
    simp only [evaluate,T.map_mul,ih,sylEval,_root_.map_pow]
    split <;> rfl

theorem qf_relators (i : Sheet) : evaluate yQ uQ (relator i)=1 := by
  rw [yQ,uQ,←map_evaluate qfMap]
  exact kills_qf_relation (.inr (.inr ⟨i,rfl⟩))

/-- Sole remaining group-theoretic hypothesis: the first generator has
not died in the explicitly presented Q_f. No Howie theorem is assumed. -/
theorem common_nonconjugate_of_yQ (N : yQ≠1) :
    ∀ c : Common, c*commonMap (mk aWord)*c⁻¹≠commonMap (mk fWord) :=
  original_common_nonconjugate yQ uQ yQ5 uQ5 qf_relators N

open Lean in
run_cmd do
  for n in [``yQ5,``uQ5,``qf_relators,``common_nonconjugate_of_yQ] do
    unless (← Lean.collectAxioms n).all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {n}"
end AK3.SSeven
