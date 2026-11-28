import AK3SSevenCurvHotFourComplete01
import AK3SSevenCurvShort

namespace AK3.SSeven.Curvature

abbrev Hot3Edge := VC×VC×Int

def SliceThree (M : VC→VC→Option Int) (G : TurnGraph VC) (p : Hot3Edge) : Prop :=
  ∀ (c : VC) (y z : Int), M p.2.1 c=some y → M c p.1=some z →
    G.residue p.1+G.residue p.2.1+G.residue c=0 →
    HotTri p.2.2 y z → p.2.2+y+z≤10000

def rem3 (G : TurnGraph VC) (a b : VC) : Fin 5 :=
  0-(G.residue a+G.residue b)

def gate3 (B : CutBucket) (last : VC→Option Int) (x : Int) : Bool :=
  decide (B.floor≤10000-2*x) && inOrder B.edges &&
  aboveAll (10000-2*x) (fun (c,y) =>
    if y≤x then
      match last c with
      | none => true
      | some z => if z≤x then decide (x+y+z≤10000) else true
    else true) B.edges

theorem gate3_sound (G : TurnGraph VC) (M : VC→VC→Option Int) (B : CutBucket)
    (a b : VC) (x : Int) (H : gate3 B (fun c=>M c a) x=true)
    (cover : ∀ c y, G.residue c=rem3 G a b → M b c=some y → B.floor < y → (c,y)∈B.edges) :
    SliceThree M G (a,b,x) := by
  intro c y z Y Z R f
  change HotTri x y z at f
  change x+y+z≤10000
  have f1 : y≤x ∧ z≤x ∧ 10000-2*x<y := by
    rcases f with ⟨_,b,d,k,_⟩
    exact ⟨b,d,by omega⟩
  have phase : G.residue c=rem3 G a b := by
    exact eq_sub_of_add_eq ((add_comm (G.residue c) (G.residue a+G.residue b)).trans R)
  simp only [gate3,Bool.and_eq_true,decide_eq_true_eq] at H
  have W := cover c y phase Y (lt_of_le_of_lt H.1.1 f1.2.2)
  have T := aboveAll_sound _ _ _ (c,y) H.1.2 H.2 W f1.2.2
  simpa only [ite_eq_left f1.1,Z,ite_eq_left f1.2.1,decide_eq_true_eq] using T

theorem selected_slices_three (M : VC→VC→Option Int) (G : TurnGraph VC) (I : VC→VC)
    (II : Function.Involutive I)
    (rev : ∀ a b, M a b=M (I b) (I a))
    (phase : ∀ a, G.residue (I a)= -G.residue a)
    (S : ∀ a b x, a.val≤(I b).val → M a b=some x → 3333<x → SliceThree M G (a,b,x))
    (a b c : VC) (x y z : Int)
    (A : M a b=some x) (B : M b c=some y) (C : M c a=some z)
    (R : G.residue a+G.residue b+G.residue c=0) : x+y+z≤10000 := by
  apply hotTri_complete M G.residue ?_ a b c x y z A B C R
  intro a b c x y z A B C R H
  by_cases J : a.val≤(I b).val
  · exact S a b x J A H.1 c y z B C R H
  · have J2 : (I b).val≤(I (I a)).val := by rw [II]; omega
    have Q : G.residue (I b)+G.residue (I a)+G.residue (I c)=0 := by
      simp only [phase]
      calc
        _ = -(G.residue a+G.residue b+G.residue c) := by abel
        _ = 0 := by rw [R,neg_zero]
    have H2 : HotTri x z y := by
      unfold HotTri at H ⊢
      omega
    have D := S (I b) (I a) x J2 ((rev _ _).symm.trans A) H.1 (I c) z y
      ((rev _ _).symm.trans C) ((rev _ _).symm.trans B) Q H2
    change x+z+y≤10000 at D
    omega

private theorem phasesFlip0B : (List.finRange 208).all (fun a=>decide (
    high0.residue (flipIndex0 a)= -high0.residue a))=true := by decide +kernel
private theorem phasesFlip1B : (List.finRange 208).all (fun a=>decide (
    high1.residue (flipIndex1 a)= -high1.residue a))=true := by decide +kernel

theorem phase_flip0 (a : VC) : high0.residue (flipIndex0 a)= -high0.residue a :=
  of_decide_eq_true (List.all_eq_true.mp phasesFlip0B a (List.mem_finRange a))
theorem phase_flip1 (a : VC) : high1.residue (flipIndex1 a)= -high1.residue a :=
  of_decide_eq_true (List.all_eq_true.mp phasesFlip1B a (List.mem_finRange a))

end AK3.SSeven.Curvature
