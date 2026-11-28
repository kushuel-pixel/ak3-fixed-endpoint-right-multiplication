import AK3TerminalAllPrepCyclicBase

namespace AK3.Terminal.Frontier
open AK3.Class31Orbit (fPi fQuot)
open AK3.LeadingN (height)
open AK3.RestartExit (degree project rowsGroup D3 xY)
open AK3.Class31Route (E3)
open AK3.RawCN (NOnly COnly)
open AK3.Terminal.Normalize (Letter normalize signSum normal_height normalize_exact normalized_identity
  anchorEval interp terminalB)
open AK3.WeightedExit.BrittonSpelling (eval)
open Verify.AtomicSemantics (Move WordState wordRun evalState)

def cyclicCuts : List ℕ := List.range 12++[13]++List.range' 53 10

def seedWord (i : ℕ) : List Letter :=
  if i≤11 then spellShort "xxYYYYYXyyyyy"
  else if i=13 then spellShort "XxxYYYYYXyyyyyx"
  else spellShort "xYYYxYYYYYXyyyyyyy"

def earlyPowers : List (ℤ×ℤ) :=
  [(0,1),(0,-1),(0,-1),(0,1),(0,1),(1,1),(2,1),(2,-1),(2,1),(-2,1),(-1,1),(1,1)]

def latePowers : List (ℤ×ℤ) :=
  [(1,1),(1,0),(1,0),(1,0),(1,-1),(1,1),(-1,1),(0,1),(0,1),(0,1)]

def seedPowers (i : ℕ) : ℤ×ℤ :=
  if i≤11 then earlyPowers[i]?.getD (0,0)
  else if i=13 then (1,1)
  else latePowers[i-53]?.getD (0,0)

def wordPow (w : List Letter) (n : ℤ) : List Letter :=
  (List.replicate n.natAbs (if n<0 then FreeGroup.invRev w else w)).flatten

private theorem copies_mul (w : List Letter) (n : ℕ) :
    FreeGroup.mk (List.replicate n w).flatten=(FreeGroup.mk w)^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.flatten_cons,←FreeGroup.mul_mk,ih,pow_succ']

theorem wordPow_exact (w : List Letter) (n : ℤ) :
    fPi (FreeGroup.mk (wordPow w n))=(fPi (FreeGroup.mk w))^n := by
  cases n with
  | ofNat n =>
    change fPi (FreeGroup.mk (wordPow w (n:ℤ)))=(fPi (FreeGroup.mk w))^(n:ℤ)
    have hn : ¬ ((n:ℤ)<0) := by omega
    simp only [wordPow,Int.natAbs_natCast,ite_eq_right hn,copies_mul,map_pow,zpow_natCast]
  | negSucc n =>
    have hn : Int.negSucc n<0 := by omega
    have e : (Int.negSucc n:ℤ)=-((n+1:ℕ):ℤ) := by omega
    simp only [wordPow,Int.natAbs_negSucc,ite_eq_left hn,copies_mul,←FreeGroup.inv_mk,map_pow,map_inv]
    rw [e,zpow_neg,zpow_natCast,inv_pow]

private theorem mul_inv_test_sound (a b : List Letter)
    (h : (normalize (a++FreeGroup.invRev b)).2.2=[] ∧ (normalize (a++FreeGroup.invRev b)).2.1=0) :
    fPi (FreeGroup.mk a)=fPi (FreeGroup.mk b) := by
  have e := (normalized_identity (a++FreeGroup.invRev b)).2 h
  rw [←FreeGroup.mul_mk,←FreeGroup.inv_mk,map_mul,map_inv] at e
  exact mul_inv_eq_one.mp e

def witnessAt (i : ℕ) : Bool :=
  let w := seedWord i
  let a := (shortCut i).1++FreeGroup.invRev (wordPow w (seedPowers i).1)
  let b := (shortCut i).2++FreeGroup.invRev (wordPow w (seedPowers i).2)
  let q := normalize w
  decide (q.2.2.length=3 ∧ signSum q.2.2=1 ∧
    (normalize a).2.2=[] ∧ (normalize a).2.1=0 ∧
    (normalize b).2.2=[] ∧ (normalize b).2.1=0)

theorem all_cyclic_cut_records :
    cyclicCuts.Nodup ∧ cyclicCuts.length=23 ∧ cyclicCuts.all witnessAt=true := by decide +kernel

theorem cyclic_cut_inside (i : ℕ) (hi : i≤62) (h : i∈cyclicCuts) :
    ∃ g : fQuot, WideCyclic g ∧ rowsGroup (project (evalState (rawCut i)))≤Subgroup.closure {g} := by
  let w := seedWord i
  let q := normalize w
  have v := List.all_eq_true.mp all_cyclic_cut_records.2.2 i h
  have vv : q.2.2.length=3 ∧ signSum q.2.2=1 ∧
    (normalize ((shortCut i).1++FreeGroup.invRev (wordPow w (seedPowers i).1))).2.2=[] ∧
    (normalize ((shortCut i).1++FreeGroup.invRev (wordPow w (seedPowers i).1))).2.1=0 ∧
    (normalize ((shortCut i).2++FreeGroup.invRev (wordPow w (seedPowers i).2))).2.2=[] ∧
    (normalize ((shortCut i).2++FreeGroup.invRev (wordPow w (seedPowers i).2))).2.1=0 := of_decide_eq_true v
  refine ⟨fPi (FreeGroup.mk w),⟨(normal_height w).trans vv.2.1,?_⟩,?_⟩
  · have hn : q.2.2≠[] := by intro nil; rw [nil] at vv; simp at vv
    have spec := normalize_exact w
    have z : interp q.2=eval q.2.2 := by unfold interp; rw [spec.2.2 hn,zpow_zero,one_mul]
    exact ⟨anchorEval q.1,q.2.2,spec.1.trans (by rw [z]),spec.2.1,by omega⟩
  · rw [short_project i hi]
    exact group_le_cyclic _ _ _
      ((mul_inv_test_sound _ _ ⟨vv.2.2.1,vv.2.2.2.1⟩).trans (wordPow_exact _ _))
      ((mul_inv_test_sound _ _ ⟨vv.2.2.2.2.1,vv.2.2.2.2.2⟩).trans (wordPow_exact _ _))

theorem arbitrary_cyclic_cut_prep (i : ℕ) (hi : i≤62) (h : i∈cyclicCuts)
    (ns : List Move) (hn : NOnly ns) :
    terminalB (wordRun ns (rawCut i))=false := by
  obtain ⟨g,hg,inside⟩ := cyclic_cut_inside i hi h
  exact cyclic_gate _ g hg inside ns hn

theorem no_literal_cyclic_cut_all_prep (i : ℕ) (hi : i≤62) (h : i∈cyclicCuts)
    (pre cs ns : List Move) (hpre : NOnly pre) (hc : COnly cs) (hn : NOnly ns) :
    wordRun (pre++(cs++ns)) (rawCut i)≠E3 ∧ wordRun (pre++(cs++ns)) (rawCut i)≠D3 :=
  prep_reject_literal _ pre cs ns (arbitrary_cyclic_cut_prep i hi h pre hpre) hc hn

theorem no_projected_cyclic_cut_all_prep (i : ℕ) (hi : i≤62) (h : i∈cyclicCuts)
    (pre : List Move) (hpre : NOnly pre) (k : ℤ) :
    ¬ ∃ cs ns : List Move, COnly cs ∧ NOnly ns ∧
      project (evalState (wordRun (pre++(cs++ns)) (rawCut i)))=(1,xY k) :=
  prep_reject_projected _ pre k (arbitrary_cyclic_cut_prep i hi h pre hpre)

open Lean in
run_cmd do
  for d in [``wordPow_exact,``all_cyclic_cut_records,``cyclic_cut_inside,``arbitrary_cyclic_cut_prep,
    ``no_literal_cyclic_cut_all_prep,``no_projected_cyclic_cut_all_prep] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"

end AK3.Terminal.Frontier
