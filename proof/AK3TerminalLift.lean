import AK3TerminalQuotient

namespace AK3.Terminal
open AK3.Class31Orbit (fQuot fNormal fPi fx)
open AK3.RestartExit (xY degree project project_basis_run project_block)
open AK3.RawCN (NOnly COnly basisOf conjOf accum conjugator accum_append cn_eval)
open Verify.AtomicSemantics (Move moveId GroupState groupRun WordState wordRun evalState eval_wordRun)
noncomputable section

abbrev Letter := Fin 2 × Bool

def opFor (right : Bool) (l : Letter) : Move :=
  if right then
    if l.1=0 then if l.2 then .m10 else .m11
    else if l.2 then .m12 else .m13
  else
    if l.1=0 then if l.2 then .m6 else .m7
    else if l.2 then .m8 else .m9

def conjugateIds (right : Bool) : List Letter → List Move
  | [] => []
  | l::s => conjugateIds right s++[opFor right l]

theorem ids_only (right : Bool) (w : List Letter) : COnly (conjugateIds right w) := by
  induction w with
  | nil => simp [conjugateIds,COnly]
  | cons l s ih =>
    intro m hm
    rw [conjugateIds,List.mem_append] at hm
    rcases hm with hm|hm
    · exact ih m hm
    · rw [List.mem_singleton] at hm
      subst m
      unfold opFor
      split <;> split <;> split <;> decide

private theorem step_left (l : Letter) :
    conjugator (opFor false l)=(FreeGroup.mk [l],1) := by
  rcases l with ⟨x,b⟩
  fin_cases x <;> cases b <;> decide +kernel

private theorem step_right (l : Letter) :
    conjugator (opFor true l)=(1,FreeGroup.mk [l]) := by
  rcases l with ⟨x,b⟩
  fin_cases x <;> cases b <;> decide +kernel

theorem ids_left (w : List Letter) (p : GroupState) :
    accum (conjugateIds false w) p=(FreeGroup.mk w*p.1,p.2) := by
  induction w with
  | nil =>
    rcases p with ⟨a,b⟩
    change (a,b)=(1*a,b)
    rw [one_mul]
  | cons l s ih =>
    rw [conjugateIds,accum_append,ih]
    simp only [accum,step_left,one_mul]
    rw [←mul_assoc,FreeGroup.mul_mk]
    rfl

theorem ids_right (w : List Letter) (p : GroupState) :
    accum (conjugateIds true w) p=(p.1,FreeGroup.mk w*p.2) := by
  induction w with
  | nil =>
    rcases p with ⟨a,b⟩
    change (a,b)=(a,1*b)
    rw [one_mul]
  | cons l s ih =>
    rw [conjugateIds,accum_append,ih]
    simp only [accum,step_right,one_mul]
    rw [←mul_assoc,FreeGroup.mul_mk]
    rfl

theorem realizes_both (a b : Verify.F) :
    ∃ cs : List Move, COnly cs ∧ conjOf cs=(a,b) := by
  refine ⟨conjugateIds false a.toWord++conjugateIds true b.toWord,?_,?_⟩
  · intro m hm
    rcases List.mem_append.mp hm with hm|hm
    · exact ids_only false _ m hm
    · exact ids_only true _ m hm
  · unfold conjOf
    rw [accum_append,ids_right,ids_left]
    simp [FreeGroup.mk_toWord]

theorem realizes_quotient_both (c d : fQuot) :
    ∃ cs : List Move, COnly cs ∧ fPi (conjOf cs).1=c ∧ fPi (conjOf cs).2=d := by
  have surj : Function.Surjective fPi := QuotientGroup.mk_surjective
  obtain ⟨a,ha⟩ := surj c
  obtain ⟨b,hb⟩ := surj d
  obtain ⟨cs,hc,eq⟩ := realizes_both a b
  exact ⟨cs,hc,by rw [eq]; exact ha,by rw [eq]; exact hb⟩

def RawProjectedEnd (p : GroupState) (z : fQuot) : Prop :=
  ∃ cs ns : List Move, COnly cs ∧ NOnly ns ∧ project (groupRun (cs++ns) p)=(1,z)

theorem rawProjected_iff (p : GroupState) (z : fQuot) :
    RawProjectedEnd p z ↔ CanEnd (project p) z := by
  constructor
  · rintro ⟨cs,ns,hc,hn,hit⟩
    refine ⟨fPi (conjOf cs).1,fPi (conjOf cs).2,ns,hn,?_⟩
    rw [cn_eval cs ns hc hn,project_basis_run,project_block] at hit
    exact hit
  · rintro ⟨a,b,ns,hn,hit⟩
    obtain ⟨cs,hc,ha,hb⟩ := realizes_quotient_both a b
    refine ⟨cs,ns,hc,hn,?_⟩
    rw [cn_eval cs ns hc hn,project_basis_run,project_block,ha,hb]
    exact hit

theorem raw_projected_exact (p : GroupState) (k : ℤ) :
    RawProjectedEnd p (xY k) ↔ CoprimeRows degree (project p) ∧
      RowGood degree fx (project p).1 ∧ RowGood degree fx (project p).2 :=
  (rawProjected_iff _ _).trans (criterion_xy _ _)

theorem word_projected_exact (p : WordState) (k : ℤ) :
    (∃ cs ns : List Move, COnly cs ∧ NOnly ns ∧ project (evalState (wordRun (cs++ns) p))=(1,xY k)) ↔
      CoprimeRows degree (project (evalState p)) ∧ RowGood degree fx (project (evalState p)).1 ∧
      RowGood degree fx (project (evalState p)).2 := by
  simp only [eval_wordRun]
  exact raw_projected_exact _ _

end
open Lean in
run_cmd do
  for d in [``ids_only,``ids_left,``ids_right,``realizes_both,``realizes_quotient_both,
    ``rawProjected_iff,``raw_projected_exact,``word_projected_exact] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"

end AK3.Terminal
