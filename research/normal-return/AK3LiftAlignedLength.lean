import AK3LiftAlignedReturn
import EndpointRowBounds
import AK3WeightedExitHNNClose

/-! Certify cyclically reduced stable-letter lengths modulo f at move 28.
These rule out every signed single-write repair with arbitrary independent
conjugations, including frames invisible to the two-color test. -/
namespace AK3.Lift.AlignedLength
open Verify.AtomicSemantics AK3.SSeven.Endpoint AK3.Lift.DeepReturn AK3.Lift.AlignedReturn
open AK3.Class31Orbit (fQuot fPi fx fy)
open AK3.WeightedExit.BrittonSpelling (Segment eval factor cyclicOK)
set_option maxRecDepth 20000

private def splitWord : Word → ℤ × List Segment
  | [] => (0,[])
  | l::ls =>
    let (k,t) := splitWord ls
    if l.1 = 0 then (0,(l.2,k)::t) else (k + (if l.2 then 1 else -1),t)

/-- Add a terminal power of y to a nonempty spelling. -/
private def addGap (d : ℤ) : List Segment → List Segment
  | [] => []
  | [a] => [(a.1,a.2+d)]
  | a::b::ls => a :: addGap d (b::ls)

private theorem eval_addGap (d : ℤ) (s : List Segment) (hs : s ≠ []) :
    eval (addGap d s) = eval s * fy^d := by
  induction s with
  | nil => contradiction
  | cons a s ih =>
    cases s with
    | nil => simp [addGap,eval,factor,zpow_add,mul_assoc]
    | cons b ls =>
      change factor a * eval (addGap d (b::ls)) = (factor a * eval (b::ls)) * fy^d
      rw [ih (by simp),mul_assoc]

private theorem rotate_product (x y : fQuot) : IsConj (x*y) (y*x) :=
  isConj_iff.mpr ⟨x⁻¹,by group⟩

private theorem eval_append (s t : List Segment) : eval (s++t) = eval s * eval t := by
  simp [eval]

/-- Contract an allowed HNN pinch at the head, then rotate its resulting
power of y to the last gap. Invalid hints leave the spelling unchanged. -/
private def contract : List Segment → List Segment
  | (true,i)::(false,j)::c::t =>
    if i % 4 = 0 then addGap (3*(i/4)+j) (c::t) else (true,i)::(false,j)::c::t
  | (false,i)::(true,j)::c::t =>
    if i % 3 = 0 then addGap (4*(i/3)+j) (c::t) else (false,i)::(true,j)::c::t
  | s => s

private theorem contract_sound (s : List Segment) : IsConj (eval s) (eval (contract s)) := by
  rcases s with _|⟨⟨a,i⟩,s⟩
  · exact IsConj.refl _
  rcases s with _|⟨⟨b,j⟩,s⟩
  · cases a <;> exact IsConj.refl _
  rcases s with _|⟨c,t⟩
  · cases a <;> cases b <;> exact IsConj.refl _
  have foldPinch (g : fQuot) (k : ℤ) (pinch : g*fy^i*g⁻¹ = fy^k) :
      IsConj (g*fy^i * (g⁻¹*fy^j * eval (c::t))) (eval (addGap (k+j) (c::t))) := by
    rw [eval_addGap _ _ (by simp),zpow_add]
    have eq : g*fy^i*(g⁻¹*fy^j*eval (c::t)) = (fy^k*fy^j)*eval (c::t) := by
      rw [← pinch]; group
    rw [eq]
    exact rotate_product _ _
  cases a <;> cases b
  · exact IsConj.refl _
  · by_cases h : i % 3 = 0
    · rw [contract,ite_eq_left h]
      change IsConj (fx⁻¹*fy^i*(fx*fy^j*eval (c::t))) _
      apply (show IsConj (fx⁻¹*fy^i*((fx⁻¹)⁻¹*fy^j*eval (c::t))) _ from foldPinch fx⁻¹ _ (by
        rw [inv_inv,← AK3.RestartFreeY.pinch (i/3),show 3*(i/3)=i by omega]))
    · rw [contract,ite_eq_right h]
  · by_cases h : i % 4 = 0
    · rw [contract,ite_eq_left h]
      apply foldPinch fx _ (by
        rw [← AK3.RestartFreeY.pinchInv (i/4),show 4*(i/4)=i by omega])
    · rw [contract,ite_eq_right h]
  · exact IsConj.refl _

private def step (n : ℕ) (s : List Segment) := contract (s.drop n ++ s.take n)

private theorem step_sound (n : ℕ) (s : List Segment) : IsConj (eval s) (eval (step n s)) := by
  apply IsConj.trans _ (contract_sound _)
  have h := rotate_product (eval (s.take n)) (eval (s.drop n))
  rwa [← eval_append,← eval_append,List.take_append_drop] at h

private def reduceAt (s : List Segment) : List ℕ → List Segment
  | [] => s
  | n::ns => reduceAt (step n s) ns

private theorem reduce_sound (s : List Segment) (ns : List ℕ) :
    IsConj (eval s) (eval (reduceAt s ns)) := by
  induction ns generalizing s with
  | nil => exact IsConj.refl _
  | cons n ns ih => exact (step_sound n s).trans (ih _)

private def signed {G : Type*} [Group G] (neg : Bool) (w : G) := if neg then w⁻¹ else w
private def row {G : Type*} (first : Bool) (p : G × G) := if first then p.1 else p.2
private def raw (br : Branch) (first neg : Bool) : Word :=
  let w := row first (wordRun (at28 br) Endpoints.start)
  if neg then FreeGroup.invRev w else w

private def startSpell (w : Word) := addGap (splitWord w).1 (splitWord w).2
private def freeEval (s : List Segment) : F :=
  (s.map (fun a => (if a.1 then X else X⁻¹)*Y^a.2)).prod

private theorem project_eval (s : List Segment) : fPi (freeEval s) = eval s := by
  induction s with
  | nil => simp [freeEval,eval]
  | cons a t ih =>
    change fPi ((if a.1 then X else X⁻¹)*Y^a.2 * freeEval t) = factor a * eval t
    cases a with | mk sg k =>
      cases sg <;> simp [factor,fx,fy,ih]

private theorem start_sound (br : Branch) (first neg : Bool) :
    IsConj (fPi (signed neg (row first (state (at28 br))))) (eval (startSpell (raw br first neg))) := by
  let w := raw br first neg
  have eq : signed neg (row first (state (at28 br))) =
      Y^(splitWord w).1 * freeEval (startSpell w) * (Y^(splitWord w).1)⁻¹ := by
    cases br <;> cases first <;> cases neg <;> decide +kernel
  rw [eq,map_mul,map_mul,map_inv,project_eval]
  change IsConj (_ * eval (startSpell w) * _⁻¹) (eval (startSpell w))
  exact isConj_iff.mpr ⟨(fPi (Y^(splitWord w).1))⁻¹,by group⟩

/-- Zero-based cut positions in the successive cyclic spellings. Each rotation
and contraction preserves conjugacy, regardless of the supplied positions. -/
private def cuts (br : Branch) (first neg : Bool) : List ℕ :=
  if first then
    let i := if neg then 14 else 17
    match br with | .plus => [i,30] | .minus => [i]
  else [14]

def stableLength : Branch → ℕ | .plus => 29 | .minus => 31

/-- A cyclically reduced spelling of the selected signed row at move 28. -/
def spelling (br : Branch) (first neg : Bool) :=
  reduceAt (startSpell (raw br first neg)) (cuts br first neg)

theorem spelling_certificate (br : Branch) (first neg : Bool) :
    cyclicOK (spelling br first neg) = true ∧
    (spelling br first neg).length = (if first then stableLength br else 13) ∧
    IsConj (fPi (signed neg (row first (state (at28 br))))) (eval (spelling br first neg)) := by
  refine ⟨?_,?_,(start_sound ..).trans (reduce_sound ..)⟩ <;>
    cases br <;> cases first <;> cases neg <;> decide +kernel

theorem certified_lengths (br : Branch) (first neg : Bool) :
    ∃ s : List Segment, cyclicOK s = true ∧
      s.length = (if first then stableLength br else 13) ∧
      IsConj (fPi (signed neg (row first (state (at28 br))))) (eval s) := by
  exact ⟨spelling br first neg,spelling_certificate br first neg⟩

/-- The two rows at step 28 are never conjugate, for either orientation of
either row, in the quotient where a successful first-row return must vanish. -/
theorem no_signed_conjugacy (br : Branch) (sa sb : Bool) :
    ¬IsConj (fPi (signed sa (state (at28 br)).1)) (fPi (signed sb (state (at28 br)).2)) := by
  obtain ⟨s,hs,ls,cs⟩ := certified_lengths br true sa
  obtain ⟨t,ht,lt,ct⟩ := certified_lengths br false sb
  intro eq
  have rel := ct.symm.trans (eq.symm.trans cs)
  obtain ⟨c,hc⟩ := isConj_iff.mp rel
  have same := AK3.WeightedExit.HNNBinding.cyclic_length_invariant s t hs ht ⟨c,hc.symm⟩
  rw [ls,lt] at same
  cases br <;> contradiction

/-- Arbitrary frames on both rows, arbitrary inversion signs, and one
multiplication into the first row cannot put it in the normal closure of f. -/
theorem no_framed_return (br : Branch) (u v : F) (sa sb : Bool) :
    (u*signed sa (state (at28 br)).1*u⁻¹) *
    (v*signed sb (state (at28 br)).2*v⁻¹) ∉ fNormal := by
  intro mem
  have eq : fPi ((u*signed sa (state (at28 br)).1*u⁻¹) *
      (v*signed sb (state (at28 br)).2*v⁻¹)) = 1 := (QuotientGroup.eq_one_iff _).mpr mem
  simp only [map_mul,map_inv,mul_eq_one_iff_eq_inv,conj_inv] at eq
  have swap : (fPi (signed sb (state (at28 br)).2))⁻¹ = fPi (signed (!sb) (state (at28 br)).2) := by
    cases sb <;> simp [signed]
  rw [swap] at eq
  apply no_signed_conjugacy br sa (!sb)
  apply isConj_iff.mpr
  refine ⟨(fPi v)⁻¹ * fPi u,?_⟩
  calc
    _ = (fPi v)⁻¹ * (fPi u*fPi (signed sa (state (at28 br)).1)*(fPi u)⁻¹) * fPi v := by group
    _ = _ := by rw [eq]; group

private theorem get_frame {x y : F} (h : Signed x y) :
    ∃ c neg, y = c*signed neg x*c⁻¹ := by
  rcases h with h|h
  · obtain ⟨c,hc⟩ := isConj_iff.mp h.symm
    exact ⟨c,false,hc.symm⟩
  · obtain ⟨c,hc⟩ := isConj_iff.mp h.symm
    exact ⟨c,true,hc.symm⟩

private def parity (w : F) := ex w % 2

@[local simp] private theorem parity_inv (w : F) : parity w⁻¹ = parity w := by
  unfold parity
  rw [ex_inv]
  omega

@[local simp] private theorem parity_conj (u v : F) : parity (u*v*u⁻¹) = parity v := by
  simp [parity]

@[local simp] private theorem parity_rev_conj (u v : F) : parity (u⁻¹*v*u) = parity v := by
  simp [parity]

private theorem parity_product (u v : F) : parity (u*v) = (parity u+parity v)%2 := by
  unfold parity
  rw [ex_mul,Int.add_emod]

private theorem odd_image {u : F} (odd : parity u = 1) : fPi u ≠ 1 := by
  intro h
  have zero := RepairFrame.normal_x ((QuotientGroup.eq_one_iff _).mp h)
  simp [parity,zero] at odd

private def guard (base p : GroupState) : ℕ → Prop
  | 0 => Signed base.1 p.1 ∧ Signed base.2 p.2 ∧ parity p.1 = 1 ∧ parity p.2 = 1
  | 1 => parity p.1 ≠ parity p.2 ∧ fPi p.1 ≠ 1
  | 2 => fPi p.1 ≠ 1
  | _ => True

private theorem guard_step (br : Branch) (p : GroupState) (m : Move) (n : ℕ)
    (h : guard (state (at28 br)) p n) :
    guard (state (at28 br)) (groupStep m p) (n+(aInc m+bInc m)) := by
  obtain ⟨u,v⟩ := p
  rcases n with _|(_|(_|n))
  · obtain ⟨hu,hv,pu,pv⟩ := h
    have reject (z : F) (hz : Signed (state (at28 br)).2 z) : fPi (u*z) ≠ 1 := by
      obtain ⟨c,sa,hc⟩ := get_frame hu
      obtain ⟨d,sb,hd⟩ := get_frame hz
      intro bad
      apply no_framed_return br c d sa sb
      rw [← hc,← hd]
      exact (QuotientGroup.eq_one_iff _).mp bad
    have pos := reject v hv
    have neg := reject v⁻¹ (signed_inv hv)
    have nonzero := odd_image pu
    cases m <;> simp_all [guard,groupStep,aInc,bInc,Verify.X,Verify.Y,parity_product] <;> omega
  · obtain ⟨opposite,nonzero⟩ := h
    change parity u ≠ parity v at opposite
    have odd (z : F) (hz : parity z = parity v) : fPi (u*z) ≠ 1 := by
      apply odd_image
      rw [parity_product,hz]
      unfold parity at *
      omega
    have pos := odd v rfl
    have neg := odd v⁻¹ (parity_inv _)
    cases m <;> simp_all [guard,groupStep,aInc,bInc,Verify.X,Verify.Y]
  · cases m <;> simp_all [guard,groupStep,aInc,bInc,Verify.X,Verify.Y]
  · cases m <;> trivial

private theorem guard_run (br : Branch) (ms : List Move) (p : GroupState) (n : ℕ)
    (h : guard (state (at28 br)) p n) :
    guard (state (at28 br)) (groupRun ms p) (n+(aCount ms+bCount ms)) := by
  induction ms generalizing n p with
  | nil => simpa [aCount,bCount,groupRun] using h
  | cons m ms ih =>
    simpa only [aCount,bCount,groupRun,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using
      ih _ _ (guard_step br p m n h)

/-- Allow every official move and make no assumption about the final second
row. Two further row multiplications, even with unlimited conjugations, do not
suffice to bring the first word into the normal closure. -/
theorem after28_needs_three (br : Branch) (ms : List Move)
    (hit : (groupRun ms (state (at28 br))).1 ∈ fNormal) : 3 ≤ aCount ms + bCount ms := by
  have initial : guard (state (at28 br)) (state (at28 br)) 0 := by
    exact ⟨Or.inl (IsConj.refl _),Or.inl (IsConj.refl _),
      by cases br <;> decide +kernel,by cases br <;> decide +kernel⟩
  have h := guard_run br ms _ 0 initial
  rw [Nat.zero_add] at h
  have vanish : fPi (groupRun ms (state (at28 br))).1 = 1 := (QuotientGroup.eq_one_iff _).mpr hit
  by_contra! small
  rcases (show aCount ms+bCount ms = 0 ∨ aCount ms+bCount ms = 1 ∨ aCount ms+bCount ms = 2 by omega) with eq|eq|eq
  · rw [eq] at h; exact odd_image h.2.2.1 vanish
  · rw [eq] at h; exact h.2 vanish
  · rw [eq] at h; exact h vanish

open Lean in
run_cmd do
  for n in [``certified_lengths,``no_signed_conjugacy,``no_framed_return,``after28_needs_three] do
    let axs ← Lean.collectAxioms n
    unless axs.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"unexpected axioms for {n}: {axs}"
    logInfo m!"{n}: {axs}"

end AK3.Lift.AlignedLength
