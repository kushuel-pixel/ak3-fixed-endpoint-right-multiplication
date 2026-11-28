import AK3SSevenCurvVecLogic

namespace AK3.SSeven.Curvature

def weightOK (d : Nat) (m : Option Int) : Bool :=
  match m with
  | none => decide (d=0)
  | some w => decide (d≠0 ∧ (d:Int)=w+7500)

theorem weightOK_sound (d : Nat) (m : Option Int) (T : weightOK d m=true) :
    bindWeight d m := by
  cases m <;> simpa [weightOK,bindWeight] using T

def triCheckAt (V : MVec) (M : VC→VC→Option Int) (i : VC) : Bool :=
  decide ((V.out i) &&& allHigh=0 ∧ (V.back i) &&& allHigh=0) &&
  (V.mask (V.phase i)).testBit (15+16*i.val) &&
  (List.finRange 208).all (fun j => triGate V i j &&
    weightOK (digit (V.out i) j) (M i j) &&
    weightOK (digit (V.back i) j) (M j i))

theorem triCheck_sound (V : MVec) (M : VC→VC→Option Int)
    (OK : ∀ i, triCheckAt V M i=true) (a b c : VC) (x y z : Int)
    (A : M a b=some x) (B : M b c=some y) (C : M c a=some z)
    (R : V.phase a+V.phase b+V.phase c=0) : x+y+z≤10000 := by
  have G (i j : VC) : triGate V i j=true ∧
      bindWeight (digit (V.out i) j) (M i j) ∧ bindWeight (digit (V.back i) j) (M j i) := by
    have P := OK i
    simp only [triCheckAt,Bool.and_eq_true] at P
    have J := List.all_eq_true.mp P.2 j (List.mem_finRange j)
    simp only [Bool.and_eq_true] at J
    exact ⟨J.1.1,weightOK_sound _ _ J.1.2,weightOK_sound _ _ J.2⟩
  have K (i : VC) : (vsmall (V.out i) ∧ vsmall (V.back i)) ∧
      (V.mask (V.phase i)).testBit (15+16*i.val)=true := by
    have Q := OK i
    simp only [triCheckAt,Bool.and_eq_true,decide_eq_true_eq] at Q
    exact Q.1
  exact mvec_triangle V M a b c x y z A B C R
    (G a b).2.1 (G b c).2.1 (G a c).2.2 (K c).2 (K b).1.1 (K a).1.2 (G a b).1

end AK3.SSeven.Curvature
