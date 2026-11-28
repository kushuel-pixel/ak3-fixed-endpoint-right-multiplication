import AK3SSevenCurvCalPacked

namespace AK3.SSeven.Curvature

def inOrderFrom {V : Type} (x : Int) : List (V×Int)→Bool
  | [] => true
  | a::as => decide (a.2≤x) && inOrderFrom a.2 as

def inOrder {V : Type} (xs : List (V×Int)) : Bool :=
  match xs with
  | [] => true
  | a::as => inOrderFrom a.2 as

theorem inOrderFrom_le {V : Type} (xs : List (V×Int)) (x : Int)
    (S : inOrderFrom x xs=true) (z : V×Int) (M : z∈xs) : z.2≤x := by
  induction xs generalizing x with
  | nil => simp at M
  | cons a as ih =>
    simp only [inOrderFrom,Bool.and_eq_true,decide_eq_true_eq] at S
    rcases List.mem_cons.mp M with E|E
    · exact E.symm ▸ S.1
    · exact (ih a.2 S.2 E).trans S.1

def aboveAll {V : Type} (q : Int) (p : V×Int→Bool) : List (V×Int)→Bool
  | [] => true
  | a::as => if q < a.2 then p a && aboveAll q p as else true

theorem aboveAll_sound {V : Type} (q : Int) (p : V×Int→Bool)
    (xs : List (V×Int)) (z : V×Int) (S : inOrder xs=true)
    (A : aboveAll q p xs=true) (M : z∈xs) (U : q<z.2) : p z=true := by
  induction xs with
  | nil => simp at M
  | cons a as ih =>
    have S1 : inOrder as=true := by
      cases as <;> simp_all [inOrder,inOrderFrom]
    by_cases H : q < a.2
    · simp only [aboveAll,ite_eq_left H,Bool.and_eq_true] at A
      rcases List.mem_cons.mp M with E|E
      · exact E.symm ▸ A.1
      · exact ih S1 A.2 E
    · rcases List.mem_cons.mp M with E|E
      · exact False.elim (H (E ▸ U))
      · have Z := inOrderFrom_le as a.2 S z E
        omega

structure ResidueRows (V : Type) where
  phase : V→Fin 5
  mat : V→V→Option Int
  row : V→Fin 5→List (V×Int)
  back : V→Fin 5→Int

def needed {V : Type} (X : ResidueRows V) (a b : V) : Fin 5 :=
  0-(X.phase a+X.phase b)

def triFrom {V : Type} (X : ResidueRows V) (D : Int) (a b : V) : Bool :=
  match X.mat a b with
  | none => true
  | some x =>
    let r := needed X a b
    aboveAll (D - x - X.back a r) (fun (c,y)=>
      match X.mat c a with
      | none => true
      | some z => decide (x+y+z≤D)) (X.row b r)

theorem tri_sound {V : Type} (X : ResidueRows V) (D : Int)
    (order : ∀ b r, inOrder (X.row b r)=true)
    (cover : ∀ b c w, X.mat b c=some w → (c,w)∈X.row b (X.phase c))
    (back : ∀ c a w, X.mat c a=some w → w≤X.back a (X.phase c))
    (a b c : V) (x y z : Int) (A : X.mat a b=some x) (B : X.mat b c=some y)
    (C : X.mat c a=some z) (R : X.phase a+X.phase b+X.phase c=0)
    (H : triFrom X D a b=true) : x+y+z≤D := by
  have r : needed X a b=X.phase c := by
    unfold needed
    exact (eq_sub_of_add_eq ((add_comm (X.phase c) (X.phase a + X.phase b)).trans R)).symm
  by_cases E : D-x-X.back a (needed X a b) < y
  · have step := aboveAll_sound _ _ (X.row b (needed X a b)) (c,y) (order _ _) (by
      simpa [triFrom,A] using H) (r.symm ▸ cover b c y B) E
    simpa [C] using step
  · have Q := back c a z C
    rw [←r] at Q
    omega

/-- To validate degree-four cycles it suffices to retain the two-edge
paths strictly above the baseline D₄−2U. -/
def halfFrom {V : Type} (X : ResidueRows V) (baseline : Int)
    (P : V→V→Fin 5→Int) (a b : V) (r : Fin 5) : Bool :=
  match X.mat a b with
  | none => true
  | some x => aboveAll (baseline-x) (fun (c,y)=>decide (x+y≤P a c (X.phase a+X.phase b)))
      (X.row b r)

theorem half_sound {V : Type} (X : ResidueRows V) (baseline : Int)
    (P : V→V→Fin 5→Int)
    (order : ∀ b r, inOrder (X.row b r)=true)
    (cover : ∀ b c w, X.mat b c=some w → (c,w)∈X.row b (X.phase c))
    (a b c : V) (x y : Int) (A : X.mat a b=some x) (B : X.mat b c=some y)
    (E : baseline<x+y)
    (H : halfFrom X baseline P a b (X.phase c)=true) :
    x+y≤ P a c (X.phase a+X.phase b) := by
  have step := aboveAll_sound _ _ (X.row b (X.phase c)) (c,y) (order _ _) (by
    simpa [halfFrom,A] using H) (cover b c y B) (by change baseline-x<y; omega)
  exact of_decide_eq_true step

theorem short_four_sound (a b c d : Int) (U D P Q : Int)
    (A : a≤U) (B : b≤U) (C : c≤U) (E : d≤U)
    (P0 : D-2*U<a+b → a+b≤P) (Q0 : D-2*U<c+d → c+d≤Q)
    (J : P+Q≤D) : a+b+c+d≤D := by
  by_contra H
  have p : D-2*U<a+b := by omega
  have q : D-2*U<c+d := by omega
  have p0 := P0 p
  have q0 := Q0 q
  omega

end AK3.SSeven.Curvature
