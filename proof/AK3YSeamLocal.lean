import AK3LeadingNSurvivorRaw

namespace AK3.YSeam
open AK3.Class31Orbit (fQuot fx fy)
open AK3.WeightedExit (r rShift r_word)
open AK3.WeightedExit.BrittonSpelling (Segment factor eval allowed)
open AK3.RestartFreeY (pinch)
noncomputable section

structure Slot where
  mate : Bool
  pos : Bool
  deriving DecidableEq

def good (a b : Slot) : Prop := a.mate≠b.mate ∨ a.pos=b.pos

def twist (j : ℤ) (a : Slot) : ℤ := if a.mate then j else 0

def h (a : Slot) : ℤ := if a.pos then 0 else 5
def g (a : Slot) : ℤ := if a.pos then -5 else 0
def origin (a : Slot) : ℤ := if a.pos then 0 else -5
def ending (a : Slot) : ℤ := if a.pos then 5 else 0

def gap (j : ℤ) (a b : Slot) : ℤ := ending a-twist j a+(twist j b+origin b)
def pinched (j : ℤ) (a b : Slot) : Prop := gap j a b%3=0

instance (j : ℤ) (a b : Slot) : Decidable (pinched j a b) := inferInstanceAs (Decidable (_%3=0))

def emit (j : ℤ) (a b : Slot) : List Segment :=
  if pinched j a b then [(a.pos,g a+4*(gap j a b/3)+h b)]
  else [(a.pos,g a),(false,gap j a b),(true,h b)]

def front (j : ℤ) (a : Slot) : fQuot := fy^(twist j a+origin a)*fx*fy^(h a)
def suffix (j : ℤ) (a : Slot) : fQuot :=
  (if a.pos then fx else fx⁻¹)*fy^(g a)*fx⁻¹*fy^(ending a-twist j a)

def slotValue (j : ℤ) (a : Slot) : fQuot :=
  let s := if a.mate then rShift j else r
  if a.pos then s else s⁻¹

theorem slot_factor (j : ℤ) (a : Slot) : front j a * suffix j a=slotValue j a := by
  rcases a with ⟨m,p⟩
  cases m <;> cases p <;>
    simp only [front,suffix,slotValue,twist,origin,h,g,ending,ite_true,Bool.false_eq_true,
      ite_false,rShift,r_word,zpow_zero,mul_one,one_mul,zero_sub,zero_add,sub_zero,add_zero]
  · group
  · group
  · rw [zpow_add,zpow_neg]
    group
  · rw [zpow_sub]
    group

theorem pinched_same_sign (j : ℤ) (hj : j%3≠0) (a b : Slot)
    (hab : good a b) (p : pinched j a b) : a.pos=b.pos := by
  rcases a with ⟨am,ap⟩
  rcases b with ⟨bm,bp⟩
  cases am <;> cases ap <;> cases bm <;> cases bp <;>
    simp [good,pinched,gap,twist,ending,origin] at hab p ⊢ <;> omega

theorem pinched_diff_mate (j : ℤ) (hj : j%3≠0) (a b : Slot)
    (hab : good a b) (p : pinched j a b) : a.mate≠b.mate := by
  have e := pinched_same_sign j hj a b hab p
  rcases a with ⟨am,ap⟩
  rcases b with ⟨bm,bp⟩
  cases am <;> cases ap <;> cases bm <;> cases bp <;>
    simp [pinched,gap,twist,ending,origin] at p e ⊢

theorem self_not_pinched (j : ℤ) (a : Slot) : ¬ pinched j a a := by
  rcases a with ⟨m,p⟩
  cases p <;> simp [pinched,gap,ending,origin]

theorem adjacent_not_both_pinched (j : ℤ) (hj : j%3≠0) (a b c : Slot)
    (hab : good a b) (hbc : good b c)
    (p : pinched j a b) : ¬ pinched j b c := by
  intro q
  have ppos := pinched_same_sign j hj a b hab p
  have qpos := pinched_same_sign j hj b c hbc q
  have pm := pinched_diff_mate j hj a b hab p
  have qm := pinched_diff_mate j hj b c hbc q
  have flip (x y z : Bool) (h : x≠y) (k : y≠z) : x=z := by
    cases x <;> cases y <;> cases z <;> simp_all
  have same : a.mate=c.mate := flip _ _ _ pm qm
  have twist_eq : twist j a=twist j c := by
    unfold twist
    rw [same]
  have e1 : gap j a b + gap j b c =
      (ending a+origin b)+(ending b+origin c) := by unfold gap; omega
  have e2 : (gap j a b + gap j b c)%3=0 := by
    unfold pinched at p q
    omega
  rw [e1] at e2
  unfold ending origin at e2
  rw [←ppos,←ppos.trans qpos] at e2
  cases hs : a.pos <;> simp [hs] at e2

theorem seam_eval (j : ℤ) (a b : Slot) :
    eval (emit j a b)=suffix j a*front j b := by
  let x := if a.pos then fx else fx⁻¹
  have rhs : suffix j a*front j b=x*fy^(g a)*(fx⁻¹*fy^(gap j a b)*fx)*fy^(h b) := by
    unfold front suffix gap
    simp only [zpow_add]
    dsimp only [x]
    group
  rw [rhs]
  by_cases p : pinched j a b
  · have eq : gap j a b=3*(gap j a b/3) := by unfold pinched at p; omega
    rw [emit,ite_eq_left p]
    simp only [eval,factor,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    calc
      _ = x*fy^(g a)*fy^(4*(gap j a b/3))*fy^(h b) := by dsimp only [x]; simp only [zpow_add]; group
      _ = _ := by
        have z := pinch (gap j a b/3)
        rw [←eq] at z
        rw [z]
  · rw [emit,ite_eq_right p]
    simp only [eval,factor,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
      ite_true,Bool.false_eq_true,ite_false,mul_one]
    change x*fy^(g a)*(fx⁻¹*fy^(gap j a b)*(fx*fy^(h b)))=_
    group

theorem seam_path (j : ℤ) (hj : j%3≠0) (a b : Slot) (hab : good a b)
    (k : ℤ) : (emit j a b ++ [(b.pos,k)]).IsChain (fun a b => allowed a b=true) := by
  by_cases p : pinched j a b
  · have s := pinched_same_sign j hj a b hab p
    rw [emit,ite_eq_left p]
    apply List.isChain_pair.mpr
    simp [allowed,s]
  · rw [emit,ite_eq_right p]
    simp only [List.cons_append,List.nil_append,List.isChain_cons_cons,List.IsChain.singleton,and_true]
    have no : gap j a b%3≠0 := p
    constructor
    · cases he : a.pos <;> simp [allowed,g,he]
    · constructor
      · simp [allowed,no]
      · cases he : b.pos <;> simp [allowed,h,he]

end
open Lean in
run_cmd do
  for d in [``slot_factor,``pinched_same_sign,``pinched_diff_mate,``self_not_pinched,
      ``adjacent_not_both_pinched,``seam_eval,``seam_path] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.YSeam
