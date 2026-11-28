import AK3TerminalLift

namespace AK3.Terminal.Frontier
open AK3.Terminal (Letter conjugateIds ids_only ids_left ids_right)
open AK3.RawCN (accum accum_append conjOf c_run)
open AK3.RestartExit (lastBlock)
open AK3.Class31Route (groupRun_append)
open Verify.AtomicSemantics (Move GroupState groupRun groupStep WordState evalState wordRun eval_wordRun)

inductive PaperMove where
  | invert (right : Bool)
  | nielsen (right fromLeft plus : Bool)
  | swap
  | conjugate (a b : List Letter)

def PaperMove.run (m : PaperMove) (p : GroupState) : GroupState :=
  match m with
  | .invert false => (p.1⁻¹,p.2)
  | .invert true => (p.1,p.2⁻¹)
  | .nielsen false l plus =>
    let q := if plus then p.2 else p.2⁻¹
    ((if l then q*p.1 else p.1*q),p.2)
  | .nielsen true l plus =>
    let q := if plus then p.1 else p.1⁻¹
    (p.1,(if l then q*p.2 else p.2*q))
  | .swap => (p.2,p.1)
  | .conjugate a b => lastBlock p (FreeGroup.mk a) (FreeGroup.mk b)

def PaperMove.raw : PaperMove → List Move
  | .invert false => [.m0]
  | .invert true => [.m1]
  | .nielsen false false false => [.m3]
  | .nielsen false false true  => [.m2]
  | .nielsen true false false => [.m5]
  | .nielsen true false true  => [.m4]
  | .nielsen false true false => [.m0,.m2,.m0]
  | .nielsen false true true  => [.m0,.m3,.m0]
  | .nielsen true true false => [.m1,.m4,.m1]
  | .nielsen true true true  => [.m1,.m5,.m1]
  | .swap => [.m2,.m5,.m1,.m0,.m2,.m0]
  | .conjugate a b => conjugateIds false a++conjugateIds true b

theorem macro_exact (m : PaperMove) (p : GroupState) :
    groupRun m.raw p=m.run p := by
  rcases p with ⟨a,b⟩
  cases m with
  | invert r => cases r <;> rfl
  | nielsen r l s =>
    cases r <;> cases l <;> cases s <;>
      (apply Prod.ext <;> simp [PaperMove.raw,PaperMove.run,groupRun,groupStep])
  | swap =>
    apply Prod.ext <;> simp only [PaperMove.raw,PaperMove.run,groupRun,groupStep] <;> group
  | conjugate w z =>
    change groupRun (conjugateIds false w++conjugateIds true z) (a,b)=_
    have hc : AK3.RawCN.COnly (conjugateIds false w++conjugateIds true z) := by
      intro m hm
      rcases List.mem_append.mp hm with hm|hm
      · exact ids_only false w m hm
      · exact ids_only true z m hm
    rw [c_run _ hc]
    have h : conjOf (conjugateIds false w++conjugateIds true z)=(FreeGroup.mk w,FreeGroup.mk z) := by
      unfold conjOf
      rw [accum_append,ids_right,ids_left,mul_one,mul_one]
    rw [h]
    rfl

def paperRun (ms : List PaperMove) (p : GroupState) : GroupState :=
  ms.foldl (fun q m => m.run q) p

theorem expanded_exact (ms : List PaperMove) (p : GroupState) :
    groupRun (ms.flatMap PaperMove.raw) p=paperRun ms p := by
  induction ms generalizing p with
  | nil => rfl
  | cons m ms ih =>
    rw [List.flatMap_cons,groupRun_append,macro_exact,ih]
    rfl

theorem literal_expanded_exact (ms : List PaperMove) (w : WordState) :
    evalState (wordRun (ms.flatMap PaperMove.raw) w)=paperRun ms (evalState w) :=
  (eval_wordRun _ _).trans (expanded_exact _ _)

open Lean in
run_cmd do
  for d in [``macro_exact,``expanded_exact,``literal_expanded_exact] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"

end AK3.Terminal.Frontier
