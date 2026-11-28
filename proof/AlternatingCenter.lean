import EndpointRowBounds
import Mathlib.Tactic.Group

/-!
# The central B in the two alternating six-multiplication schedules

The original move tape may have arbitrary conjugations and row inversions.
In the common quotient, the prefix before the first B preserves a trivial
second row. Reading from either end then puts the same central first row
in the respective two-factor set.
-/

namespace AK3.SSeven.Endpoint.AlternatingCenter

open Verify.AtomicSemantics
open FreeGroup (mk)
open AK3.Class31Route (groupRun_append undo undoMove undoRun)
set_option autoImplicit false
set_option maxRecDepth 16000

private def multiplicationRow (m : Move) : Option Bool :=
  if aInc m = 1 then some true else if bInc m = 1 then some false else none

/-- Keep the right multiplications, with true for A and false for B. -/
def multiplicationSchedule (ms : List Move) : List Bool := ms.filterMap multiplicationRow

/-- The two alternating schedules, in forward order. -/
def IsAlternatingSix (ms : List Move) : Prop :=
  multiplicationSchedule ms = [true, false, true, false, true, false] ∨
    multiplicationSchedule ms = [false, true, false, true, false, true]

def targetRow : Common := commonMap (mk aWord)

def TwoFactors (f w : Common) : Prop :=
  ∃ u v, Signed f u ∧ Signed f v ∧ w = u*v

private theorem two_inv {f w : Common} (H : TwoFactors f w) : TwoFactors f w⁻¹ := by
  obtain ⟨u,v,U,V,h⟩ := H
  exact ⟨v⁻¹,u⁻¹,signed_inv V,signed_inv U,by rw [h,mul_inv_rev]⟩

@[simp] theorem two_inv_iff {f w : Common} : TwoFactors f w⁻¹ ↔ TwoFactors f w :=
  ⟨fun h => by simpa only [inv_inv] using two_inv h, two_inv⟩

private theorem two_conj {f w : Common} (c : Common) (H : TwoFactors f w) :
    TwoFactors f (c*w*c⁻¹) := by
  obtain ⟨u,v,U,V,h⟩ := H
  exact ⟨c*u*c⁻¹,c*v*c⁻¹,(signed_conj_iff c).mpr U,(signed_conj_iff c).mpr V,
     by rw [h,conj_mul]⟩

@[simp] theorem two_conj_iff {f w : Common} (c : Common) :
    TwoFactors f (c*w*c⁻¹) ↔ TwoFactors f w := by
  refine ⟨fun h => ?_, two_conj c⟩
  simpa [mul_assoc] using two_conj c⁻¹ h

@[simp] theorem two_invconj_iff {f w : Common} (c : Common) :
    TwoFactors f (c⁻¹*w*c) ↔ TwoFactors f w := by
  simpa only [inv_inv] using two_conj_iff (f:=f) (w:=w) c⁻¹

private inductive PrefixPhase where
  | beforeB
  | afterB
  | afterA
  | other

private def advancePrefix : PrefixPhase → Bool → PrefixPhase
  | .beforeB, true => .beforeB
  | .beforeB, false => .afterB
  | .afterB, true => .afterA
  | _, _ => .other

private def PrefixGood (f : Common) (s : GroupState) : PrefixPhase → Prop
  | .beforeB => Signed f (commonMap s.1) ∧ commonMap s.2 = 1
  | .afterB => Signed f (commonMap s.1) ∧ Signed f (commonMap s.2)
  | .afterA => TwoFactors f (commonMap s.1) ∧ Signed f (commonMap s.2)
  | .other => True

private theorem prefix_step (f : Common) (s : GroupState) (m : Move) (z : PrefixPhase)
    (H : PrefixGood f s z) :
    PrefixGood f (groupStep m s) ((multiplicationRow m).elim z (advancePrefix z)) := by
  rcases s with ⟨p, q⟩
  cases z <;> cases m <;>
    simp_all [multiplicationRow, aInc, bInc, advancePrefix, PrefixGood, groupStep, Verify.X, Verify.Y]
  · exact ⟨_, _, H.1, H.2, rfl⟩
  · exact ⟨_, _, H.1, signed_inv H.2, rfl⟩

private theorem prefix_run (f : Common) (ms : List Move) (s : GroupState) (z : PrefixPhase)
    (H : PrefixGood f s z) :
    PrefixGood f (groupRun ms s) ((multiplicationSchedule ms).foldl advancePrefix z) := by
  induction ms generalizing s z with
  | nil => exact H
  | cons m ms ih =>
    have E : (multiplicationSchedule (m :: ms)).foldl advancePrefix z =
        (multiplicationSchedule ms).foldl advancePrefix
          ((multiplicationRow m).elim z (advancePrefix z)) := by
      cases R : multiplicationRow m <;> simp [multiplicationSchedule, R]
    rw [groupRun, E]
    exact ih _ _ (prefix_step f s m z H)

private theorem before_center (f : Common) (ms : List Move) (s : GroupState)
    (P : multiplicationSchedule ms = [false, true] ∨
      multiplicationSchedule ms = [true, false, true])
    (H : Signed f (commonMap s.1) ∧ commonMap s.2 = 1) :
    TwoFactors f (commonMap (groupRun ms s).1) ∧ Signed f (commonMap (groupRun ms s).2) := by
  have C := prefix_run f ms s .beforeB H
  rcases P with P | P <;> simpa only [P, List.foldl_cons, List.foldl_nil, advancePrefix, PrefixGood]
    using C

private theorem multiplicationSchedule_split (ms : List Move) (xs ys : List Bool) (v : Bool)
    (E : multiplicationSchedule ms = xs ++ v :: ys) :
    ∃ p m q, ms = p ++ m :: q ∧ multiplicationSchedule p = xs ∧ multiplicationRow m = some v ∧ multiplicationSchedule q = ys := by
  induction ms generalizing xs with
  | nil =>
    cases xs <;> simp [multiplicationSchedule] at E
  | cons k ms ih =>
    cases T : multiplicationRow k with
    | none =>
      have L : multiplicationSchedule ms = xs ++ v :: ys := by simpa [multiplicationSchedule,List.filterMap_cons,T] using E
      obtain ⟨p,m,q,M,X,V,Y⟩ := ih _ L
      refine ⟨k::p,m,q,by simp only [List.cons_append,M],?_,V,Y⟩
      simpa [multiplicationSchedule,List.filterMap_cons,T] using X
    | some b =>
      have L : b :: multiplicationSchedule ms = xs ++ v :: ys := by
        simpa [multiplicationSchedule,List.filterMap_cons,T] using E
      cases xs with
      | nil =>
        have K := List.cons.inj L
        exact ⟨[],k,ms,rfl,rfl,T.trans (congrArg some K.1),K.2⟩
      | cons a xs =>
        have K := List.cons.inj L
        obtain ⟨p,m,q,M,X,V,Y⟩ := ih _ K.2
        refine ⟨k::p,m,q,by simp only [List.cons_append,M],?_,V,Y⟩
        simp [multiplicationSchedule,T,K.1,← X]

private theorem multiplicationSchedule_undo (ms : List Move) : multiplicationSchedule (undo ms) = (multiplicationSchedule ms).reverse := by
  have R : ∀ m, multiplicationRow (undoMove m) = multiplicationRow m := by intro m; cases m <;> rfl
  simp only [multiplicationSchedule,undo,List.filterMap_map,Function.comp_def,R,List.filterMap_reverse]

private theorem middle_B_effect (m : Move) (s : GroupState) (R : multiplicationRow m = some false) :
    commonMap (groupStep m s).1 = commonMap s.1 ∧
    (commonMap (groupStep m s).2 = commonMap s.2 * commonMap s.1 ∨
      commonMap (groupStep m s).2 = commonMap s.2 * (commonMap s.1)⁻¹) := by
  rcases s with ⟨p, q⟩
  cases m <;> simp_all [multiplicationRow, aInc, bInc, groupStep]

/-- The central B changes p to t by one multiplication by w or its inverse. -/
def CentralTransition (p w t : Common) : Prop :=
  Signed fC p ∧ Signed targetRow t ∧ TwoFactors fC w ∧ TwoFactors targetRow w ∧
    (t = p * w ∨ t = p * w⁻¹)

/-- Both alternating tapes force one central transition in the common quotient. -/
theorem alternating_shared_center (ms : List Move) (H : groupRun ms fixedStart = fixedEnd)
    (P : IsAlternatingSix ms) : ∃ p w t : Common, CentralTransition p w t := by
  suffices Cut : ∃ pre m post, ms = pre ++ m :: post ∧ multiplicationRow m = some false ∧
      (multiplicationSchedule pre = [false, true] ∨ multiplicationSchedule pre = [true, false, true]) ∧
      (multiplicationSchedule (undo post) = [false, true] ∨
        multiplicationSchedule (undo post) = [true, false, true]) by
    obtain ⟨pre, m, post, M, R, L, U⟩ := Cut
    let s := groupRun pre fixedStart
    let t := groupStep m s
    have S : TwoFactors fC (commonMap s.1) ∧ Signed fC (commonMap s.2) :=
      before_center fC pre fixedStart L ⟨Or.inl (IsConj.refl _), common_r⟩
    have End : groupRun post t = fixedEnd := by
      simpa only [M, groupRun_append, groupRun] using H
    have Back : groupRun (undo post) fixedEnd = t := by
      rw [← End]
      exact undoRun post t
    have T := before_center targetRow (undo post) fixedEnd U ⟨Or.inl (IsConj.refl _), common_b⟩
    rw [Back] at T
    obtain ⟨K, E⟩ := middle_B_effect m s R
    exact ⟨commonMap s.2, commonMap s.1, commonMap t.2, S.2, T.2, S.1, K ▸ T.1, E⟩
  rcases P with P | P
  · obtain ⟨pre, m, post, M, X, R, Y⟩ :=
      multiplicationSchedule_split ms [true, false, true] [true, false] false P
    exact ⟨pre, m, post, M, R, Or.inr X, Or.inl (by rw [multiplicationSchedule_undo, Y]; rfl)⟩
  · obtain ⟨pre, m, post, M, X, R, Y⟩ :=
      multiplicationSchedule_split ms [false, true] [true, false, true] false P
    exact ⟨pre, m, post, M, R, Or.inl X, Or.inr (by rw [multiplicationSchedule_undo, Y]; rfl)⟩

private theorem isConj_inv_both {a b : Common} (H : IsConj a b) : IsConj a⁻¹ b⁻¹ := by
  obtain ⟨c,h⟩ := isConj_iff.mp H
  exact isConj_iff.mpr ⟨c,by rw [← conj_inv,h]⟩

private theorem overlap {f a p : Common} (F : Signed f p) (A : Signed a p) : Signed f a := by
  rcases F with F | F <;> rcases A with A | A
  · exact Or.inl (A.symm.trans F)
  · exact Or.inr (by simpa only [inv_inv] using isConj_inv_both (A.symm.trans F))
  · exact Or.inr (A.symm.trans F)
  · exact Or.inl (by simpa only [inv_inv] using isConj_inv_both (A.symm.trans F))

def heightC (g : Common) : Int := (commonY g).toAdd

private theorem height_mul (g h : Common) : heightC (g*h) = heightC g + heightC h :=
  congrArg Multiplicative.toAdd (_root_.map_mul commonY g h)

private theorem height_inv (g : Common) : heightC g⁻¹ = -heightC g :=
  congrArg Multiplicative.toAdd (_root_.map_inv commonY g)

private theorem height_conj (g h : Common) : heightC (g*h*g⁻¹) = heightC h := by
  rw [height_mul,height_mul,height_inv]
  omega

private theorem height_signed {f g : Common} (H : Signed f g) :
    heightC g = heightC f ∨ heightC g = -heightC f := by
  rcases H with H | H
  · left
    obtain ⟨c,H⟩ := isConj_iff.mp H
    calc
      heightC g = heightC (c*g*c⁻¹) := (height_conj c g).symm
      _ = heightC f := congrArg heightC H
  · right
    obtain ⟨c,H⟩ := isConj_iff.mp H
    calc
      heightC g = heightC (c*g*c⁻¹) := (height_conj c g).symm
      _ = heightC f⁻¹ := congrArg heightC H
      _ = -heightC f := height_inv f

private theorem height_f : heightC fC = -1 := ey_f
private theorem height_a : heightC targetRow = -1 := ey_a

def CommOf (f q : Common) : Prop :=
  ∃ c h : Common, c*q*c⁻¹=f*h*f⁻¹*h⁻¹

private theorem opposite_pair {f u v : Common}
    (U : IsConj u f) (V : IsConj v f⁻¹) : CommOf f (u*v) := by
  obtain ⟨c,C⟩ := isConj_iff.mp U
  obtain ⟨d,D⟩ := isConj_iff.mp V
  refine ⟨c,c*d⁻¹,?_⟩
  have K : u=c⁻¹*f*c := by rw [← C]; group
  have L : v=d⁻¹*f⁻¹*d := by rw [← D]; group
  rw [K,L]
  group

private theorem balanced_factors_comm {f q : Common}
    (F : heightC f = -1) (Q : heightC q = 0) (T : TwoFactors f q) : CommOf f q := by
  obtain ⟨u,v,U,V,E⟩ := T
  have UV : heightC u + heightC v = 0 :=
    ((congrArg heightC E).trans (height_mul u v)).symm.trans Q
  rcases U with U | U <;> rcases V with V | V
  · have H := (isConj_iff_eq.mp (commonY.map_isConj U))
    have J := (isConj_iff_eq.mp (commonY.map_isConj V))
    have X : heightC u=heightC f := congrArg Multiplicative.toAdd H
    have Y : heightC v=heightC f := congrArg Multiplicative.toAdd J
    omega
  · rw [E]
    exact opposite_pair U V
  · obtain ⟨c,h,R⟩ := opposite_pair V U
    refine ⟨c*u⁻¹,h,?_⟩
    rw [E,← R]
    group
  · have H := (isConj_iff_eq.mp (commonY.map_isConj U))
    have J := (isConj_iff_eq.mp (commonY.map_isConj V))
    have X : heightC u=heightC f⁻¹ := congrArg Multiplicative.toAdd H
    have Y : heightC v=heightC f⁻¹ := congrArg Multiplicative.toAdd J
    rw [height_inv] at X Y
    omega

private theorem comm_conjugate {f q : Common} (H : CommOf f q) (d : Common) :
    CommOf f (d*q*d⁻¹) := by
  obtain ⟨c,h,H⟩ := H
  refine ⟨c*d⁻¹,h,?_⟩
  calc
    (c*d⁻¹)*(d*q*d⁻¹)*(c*d⁻¹)⁻¹ = c*q*c⁻¹ := by group
    _ = _ := H

private theorem comm_inverse {f q : Common} (H : CommOf f q) : CommOf f q⁻¹ := by
  obtain ⟨c,h,H⟩ := H
  refine ⟨h⁻¹*c,h⁻¹,?_⟩
  have K : c*q⁻¹*c⁻¹ = (f*h*f⁻¹*h⁻¹)⁻¹ := by rw [← H,conj_inv]
  calc
    (h⁻¹*c)*q⁻¹*(h⁻¹*c)⁻¹ = h⁻¹*(c*q⁻¹*c⁻¹)*h := by group
    _ = _ := by rw [K]; group

private theorem signed_orient_same {p t : Common} (F : Signed fC p) (A : Signed targetRow t)
    (E : heightC t = heightC p) :
    (IsConj p fC ∧ IsConj t targetRow) ∨ (IsConj p⁻¹ fC ∧ IsConj t⁻¹ targetRow) := by
  rcases F with F | F <;> rcases A with A | A
  · exact Or.inl ⟨F,A⟩
  · have X : heightC p=heightC fC :=
      congrArg Multiplicative.toAdd (isConj_iff_eq.mp (commonY.map_isConj F))
    have Y : heightC t=heightC targetRow⁻¹ :=
      congrArg Multiplicative.toAdd (isConj_iff_eq.mp (commonY.map_isConj A))
    rw [height_inv,height_a] at Y
    rw [height_f] at X
    omega
  · have X : heightC p=heightC fC⁻¹ :=
      congrArg Multiplicative.toAdd (isConj_iff_eq.mp (commonY.map_isConj F))
    have Y : heightC t=heightC targetRow :=
      congrArg Multiplicative.toAdd (isConj_iff_eq.mp (commonY.map_isConj A))
    rw [height_inv,height_f] at X
    rw [height_a] at Y
    omega
  · exact Or.inr ⟨by simpa only [inv_inv] using isConj_inv_both F,
      by simpa only [inv_inv] using isConj_inv_both A⟩

/-- The exact simultaneous commutator condition for a discrepancy in the common quotient. -/
def ExactOrientedZero : Prop :=
  ∃ d : Common,
    CommOf fC (fC⁻¹ * (d*targetRow*d⁻¹)) ∧
    CommOf targetRow (fC⁻¹ * (d*targetRow*d⁻¹))

private theorem bind_oriented {p w t : Common}
    (P : IsConj p fC) (T : IsConj t targetRow) (E : t=p*w)
    (F : CommOf fC w) (A : CommOf targetRow w) : ExactOrientedZero := by
  obtain ⟨c,C⟩ := isConj_iff.mp P
  obtain ⟨d,D⟩ := isConj_iff.mp T
  have H : d⁻¹*targetRow*d=t := by rw [← D]; group
  have R : fC⁻¹*((c*d⁻¹)*targetRow*(c*d⁻¹)⁻¹) = c*w*c⁻¹ := by
    rw [← C]
    calc
      (c*p*c⁻¹)⁻¹*((c*d⁻¹)*targetRow*(c*d⁻¹)⁻¹)
        = (c*p*c⁻¹)⁻¹*(c*(d⁻¹*targetRow*d)*c⁻¹) := by group
      _ = c*w*c⁻¹ := by rw [H,E]; group
  exact ⟨c*d⁻¹,R ▸ comm_conjugate F c,R ▸ comm_conjugate A c⟩

private theorem normalize_zero {p q t : Common}
    (P : Signed fC p) (T : Signed targetRow t) (H : heightC t = heightC p)
    (F : CommOf fC q) (A : CommOf targetRow q)
    (E : t=p*q ∨ t=p*q⁻¹) : ExactOrientedZero := by
  suffices K : ∀ w : Common, t=p*w → CommOf fC w → CommOf targetRow w → ExactOrientedZero by
    rcases E with E | E
    · exact K q E F A
    · exact K q⁻¹ E (comm_inverse F) (comm_inverse A)
  intro w E F A
  rcases signed_orient_same P T H with ⟨P,T⟩ | ⟨P,T⟩
  · exact bind_oriented P T E F A
  · have R : t⁻¹ = p⁻¹*(p*w⁻¹*p⁻¹) := by rw [E]; group
    exact bind_oriented P T R (comm_conjugate (comm_inverse F) p)
      (comm_conjugate (comm_inverse A) p)

private theorem height_increment {p w t : Common} (H : CentralTransition p w t) :
    heightC t = heightC p + heightC w ∨ heightC t = heightC p - heightC w := by
  rcases H.2.2.2.2 with E | E
  · exact Or.inl ((congrArg heightC E).trans (height_mul p w))
  · right
    rw [E, height_mul, height_inv]
    omega

private theorem two_factor_exponents {f w : Common} (F : heightC f = -1)
    (H : TwoFactors f w) : heightC w = 0 ∨ heightC w = 2 ∨ heightC w = -2 := by
  obtain ⟨u, v, U, V, E⟩ := H
  have A := height_signed U
  have B := height_signed V
  have C : heightC w = heightC u + heightC v := by rw [E, height_mul]
  omega

/-- At zero exponent the central transition gives the exact oriented condition. -/
theorem central_zero_oriented {p w t : Common} (H : CentralTransition p w t)
    (Z : heightC w = 0) : ExactOrientedZero := by
  have E := height_increment H
  have same : heightC t = heightC p := by omega
  obtain ⟨F, A, U, V, T⟩ := H
  exact normalize_zero F A same (balanced_factors_comm height_f Z U)
    (balanced_factors_comm height_a Z V) T

private theorem signed_overlap {f a p : Common} (F : Signed f p) (A : Signed a p) : Signed f a := by
  rcases F with F | F <;> rcases A with A | A
  · exact Or.inl (A.symm.trans F)
  · exact Or.inr (by simpa only [inv_inv] using isConj_inv_both (A.symm.trans F))
  · exact Or.inr (A.symm.trans F)
  · exact Or.inl (by simpa only [inv_inv] using isConj_inv_both (A.symm.trans F))

/-- Signed nonconjugacy of the fixed rows forces a nonidentity shared row. -/
theorem central_row_ne_one_of_not_signed {p w t : Common} (H : CentralTransition p w t)
    (N : ¬ Signed fC targetRow) : w ≠ 1 := by
  obtain ⟨F, A, _, _, E⟩ := H
  intro W
  have T : t = p := by
    rcases E with E | E <;> simpa only [W, inv_one, mul_one] using E
  exact N (signed_overlap F (T ▸ A))

/-- The exact zero-exponent condition or a central row with exponent 2 or -2. -/
theorem alternating_center_alternative (ms : List Move) (H : groupRun ms fixedStart = fixedEnd)
    (P : IsAlternatingSix ms) :
    ExactOrientedZero ∨ ∃ p w t : Common, CentralTransition p w t ∧
      (heightC w = 2 ∨ heightC w = -2) ∧ heightC t = -heightC p := by
  obtain ⟨p, w, t, C⟩ := alternating_shared_center ms H P
  by_cases Z : heightC w = 0
  · exact Or.inl (central_zero_oriented C Z)
  have W := two_factor_exponents height_f C.2.2.1
  have F := height_signed C.1
  have A := height_signed C.2.1
  rw [height_f] at F
  rw [height_a] at A
  have E := height_increment C
  exact Or.inr ⟨p, w, t, C, by omega, by omega⟩

/-- The alternating center alternative for the exact word-level S-to-(a,b) tape. -/
theorem alternating_center_word (ms : List Move)
    (H : wordRun ms AK3.Class31Route.S = inputPair) (P : IsAlternatingSix ms) :
    ExactOrientedZero ∨ ∃ p w t : Common, CentralTransition p w t ∧
      (heightC w = 2 ∨ heightC w = -2) ∧ heightC t = -heightC p := by
  rw [exact_seed.1] at H
  have R := eval_wordRun ms (fWord, rWord)
  exact alternating_center_alternative ms (R.symm.trans (congrArg evalState H)) P

open Lean in
run_cmd do
  for n in [``alternating_shared_center, ``central_zero_oriented, ``central_row_ne_one_of_not_signed,
      ``alternating_center_alternative, ``alternating_center_word] do
    unless (← Lean.collectAxioms n).all
        (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {n}"

end AK3.SSeven.Endpoint.AlternatingCenter
