import AK3WeightedExitBoundaryPrefix

namespace AK3.WeightedExit.BrittonSpelling
open AK3.Class31Orbit (fQuot fx fy)
open AK3.RestartFreeY (pinch)
open AK3.RestartExit (xY project)
noncomputable section

/-- A sign true denotes x, false denotes X; exponent is the following y gap. -/
abbrev Segment := Bool × ℤ
def factor (a : Segment) : fQuot := (if a.1 then fx else fx⁻¹)*fy^a.2
def eval (s : List Segment) : fQuot := (s.map factor).prod

def allowed (a b : Segment) : Bool :=
  if a.1=b.1 then true
  else if a.1 then decide (a.2%4≠0) else decide (a.2%3≠0)

def cyclicOK (s : List Segment) : Bool :=
  (s.zip (s.drop 1 ++ s.take 1)).all (fun a => allowed a.1 a.2)

def spelling6 (j : ℤ) : List Segment :=
  [(true,0),(true,-5),(false,5+j),(true,0),(true,-5),(false,5-j)]

def spelling4 (j t : ℤ) : List Segment :=
  [(true,0),(true,-5+4*t),(true,-5),(false,5-j)]

def squareSpelling (k : ℤ) : List Segment := [(true,k),(true,k)]

private theorem eval6 (j : ℤ) : eval (spelling6 j)=r*rShift j := by
  rw [r_word]
  unfold spelling6 eval factor rShift
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,ite_true,Bool.false_eq_true,ite_false,zpow_zero,
    mul_one,←zpow_neg]
  rw [zpow_add,zpow_sub]
  rw [r_word]
  group

private theorem drop_pinch (j t : ℤ) (ht : 5+j=3*t) :
    eval (spelling6 j)=eval (spelling4 j t) := by
  unfold spelling6 spelling4 eval factor
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,ite_true,Bool.false_eq_true,ite_false,zpow_zero,mul_one]
  calc
    _ = fx*fx*fy^(-5:ℤ)*(fx⁻¹*fy^(5+j)*fx)*fx*fy^(-5:ℤ)*fx⁻¹*fy^(5-j) := by group
    _ = _ := by rw [ht,pinch,zpow_add]; group

private theorem ok6 (j : ℤ) (hj : j%3=0) : cyclicOK (spelling6 j)=true := by
  simp [cyclicOK,spelling6,allowed,show (5+j)%3≠0 by omega,show (5-j)%3≠0 by omega]

private theorem ok4 (j t : ℤ) (hj : j%3=1) : cyclicOK (spelling4 j t)=true := by
  simp [cyclicOK,spelling4,allowed,show (5-j)%3≠0 by omega]

theorem square_witness (k : ℤ) :
    cyclicOK (squareSpelling k)=true ∧ eval (squareSpelling k)=(xY k)^2 ∧
      (squareSpelling k).length=2 := by
  constructor
  · simp [cyclicOK,squareSpelling,allowed]
  · constructor
    · simp [eval,squareSpelling,factor,pow_two]
    · rfl

private theorem sign_flip (j : ℤ) :
    r*rShift j = (r*fy^j)*(r*rShift (-j))*(r*fy^j)⁻¹ := by
  unfold rShift
  rw [zpow_neg]
  group

/-- Pure checked spelling and pinch calculation. The cyclic-length
conjugacy theorem is deliberately not assumed in this statement. -/
theorem mixed_left_cyclic_witness (j : ℤ) :
    ∃ (s : List Segment) (c : fQuot),
      cyclicOK s=true ∧ (project (mixedPrefix j)).1=c*eval s*c⁻¹ ∧
      s.length=(if j%3=0 then 6 else 4) := by
  rw [mixed_prefix_project]
  change ∃ (s : List Segment) (c : fQuot),
    cyclicOK s=true ∧ r*rShift j=c*eval s*c⁻¹ ∧
    s.length=(if j%3=0 then 6 else 4)
  by_cases hz : j%3=0
  · refine ⟨spelling6 j,1,ok6 j hz,?_,?_⟩
    · rw [eval6,inv_one,one_mul,mul_one]
    · simp [hz,spelling6]
  · by_cases ho : j%3=1
    · let t := (5+j)/3
      have ht : 5+j=3*t := by dsimp [t]; omega
      refine ⟨spelling4 j t,1,ok4 j t ho,?_,?_⟩
      · rw [inv_one,one_mul,mul_one,←drop_pinch j t ht,eval6]
      · simp [hz,spelling4]
    · have hn : (-j)%3=1 := by omega
      let t := (5+(-j))/3
      have ht : 5+(-j)=3*t := by dsimp [t]; omega
      refine ⟨spelling4 (-j) t,r*fy^j,ok4 (-j) t hn,?_,?_⟩
      · rw [←drop_pinch (-j) t ht,eval6]
        exact sign_flip j
      · simp [hz,spelling4]

/-- Explicit interface for the remaining HNN conjugacy-length theorem.
This corollary is conditional; no extra axioms are attached to the module. -/
theorem no_squared_conjugate_of_length
    (conjLen : ∀ s t : List Segment, cyclicOK s=true → cyclicOK t=true →
       (∃ c : fQuot, eval s=c*eval t*c⁻¹) → s.length=t.length)
    (j k : ℤ) (d : fQuot) :
    (project (mixedPrefix j)).1≠d*(xY k)^2*d⁻¹ := by
  intro e
  obtain ⟨s,c,hs,shape,n⟩ := mixed_left_cyclic_witness j
  obtain ⟨ht,ev,m⟩ := square_witness k
  have h : eval s=(c⁻¹*d)*eval (squareSpelling k)*(c⁻¹*d)⁻¹ := by
    calc
      _ = c⁻¹*(c*eval s*c⁻¹)*c := by group
      _ = _ := by rw [←shape,e,ev]; group
  have contradiction := conjLen s _ hs ht ⟨_,h⟩
  rw [n,m] at contradiction
  split at contradiction <;> contradiction

end
open Lean in
run_cmd do
  for d in [``square_witness,``mixed_left_cyclic_witness,``no_squared_conjugate_of_length] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.WeightedExit.BrittonSpelling
