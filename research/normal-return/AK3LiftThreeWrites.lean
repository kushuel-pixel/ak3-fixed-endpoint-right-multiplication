import AK3LiftAlignedLength

/-! Expand any three right multiplications into a product of signed conjugates.
Record the stable-letter signs at the two starting states for the planar check. -/
namespace AK3.Lift.ThreeWrites
open Verify.AtomicSemantics AK3.SSeven.Endpoint AK3.Lift.DeepReturn AK3.Lift.AlignedReturn
open AK3.Class31Orbit (fPi)
set_option maxRecDepth 20000

def plusSigns : String := "xXxxXxxXXXXxxxXxXXxxXxxXxxXXX"
def minusSigns : String := "xxxxXXxXXxXXxxXxXXxxXxxXxxXXXXx"
def secondSigns : String := "xxXxxXxxXXXXx"

theorem positive_spellings (br : Branch) (first : Bool) :
    let neg := match br with | .plus => false | .minus => first
    let s := AlignedLength.spelling br first neg
    let w := if first then (state (at28 br)).1 else (state (at28 br)).2
    AK3.WeightedExit.BrittonSpelling.cyclicOK s = true ∧
    IsConj (fPi (if neg then w⁻¹ else w)) (AK3.WeightedExit.BrittonSpelling.eval s) ∧
    String.ofList (s.map (fun z => if z.1 then 'x' else 'X')) =
      (if first then (match br with | .plus => plusSigns | .minus => minusSigns) else secondSigns) := by
  intro neg s w
  have cert := AlignedLength.spelling_certificate br first neg
  refine ⟨cert.1,cert.2.2,?_⟩
  cases br <;> cases first <;> decide +kernel

private def invertSigns (s : List Char) := s.reverse.map (fun c => if c = 'x' then 'X' else 'x')

/-- In a disconnected diagram the mixed two-boundary component has one
exceptional face. Its long boundary must spell a bridge followed by the two
oppositely oriented sides of the same loop strip. -/
def mixedLayout (long short : List Char) (i j : ℕ) : Bool :=
  let w := long.rotate i
  let n := short.length
  let h := (long.length-n)/2
  w.take n == short.rotate j && (w.drop n).take h == invertSigns (w.drop (n+h))

theorem no_mixed_layout (br : Branch) :
    let long := (match br with | .plus => plusSigns | .minus => minusSigns).toList
    ∀ (i : Fin long.length) (j : Fin secondSigns.toList.length),
      mixedLayout long secondSigns.toList i j = false := by
  cases br <;> decide +kernel

/-- true denotes a write to the first row. -/
def trace : List Move → List Bool
  | [] => []
  | m::ms => match m with
    | .m2 | .m3 => true :: trace ms
    | .m4 | .m5 => false :: trace ms
    | _ => trace ms

private theorem trace_length (ms : List Move) : (trace ms).length = aCount ms + bCount ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih => cases m <;> simp [trace,aCount,bCount,aInc,bInc,ih] <;> omega

structure Piece where
  first : Bool
  neg : Bool
  frame : F

def term (base : GroupState) (p : Piece) : F :=
  let w := if p.first then base.1 else base.2
  p.frame * (if p.neg then w⁻¹ else w) * p.frame⁻¹

private def readPieces (base : GroupState) (xs : List Piece) := (xs.map (term base)).prod
private def flip (x : Piece) := {x with neg := !x.neg}
private def turn (g : F) (x : Piece) := {x with frame := g*x.frame}

private theorem flip_val (base : GroupState) (x : Piece) : term base (flip x) = (term base x)⁻¹ := by
  rcases x with ⟨i,s,g⟩; cases i <;> cases s <;> simp [flip,term,mul_assoc]
private theorem turn_val (base : GroupState) (x : Piece) (g : F) :
    term base (turn g x) = g * term base x * g⁻¹ := by
  rcases x with ⟨i,s,c⟩; cases i <;> cases s <;> simp [turn,term,mul_assoc]

private def invert (xs : List Piece) := (xs.map flip).reverse
private theorem read_invert (base : GroupState) (xs : List Piece) :
    readPieces base (invert xs) = (readPieces base xs)⁻¹ := by
  induction xs with
  | nil => simp [readPieces,invert]
  | cons x xs ih =>
    change readPieces base ((flip x :: xs.map flip).reverse) = (term base x * readPieces base xs)⁻¹
    simpa [readPieces,invert,flip_val] using congrArg (· * (term base x)⁻¹) ih

private theorem read_turn (base : GroupState) (xs : List Piece) (g : F) :
    readPieces base (xs.map (turn g)) = g * readPieces base xs * g⁻¹ := by
  induction xs with
  | nil => simp [readPieces]
  | cons x xs ih =>
    change term base (turn g x) * readPieces base (xs.map (turn g)) = g*(term base x*readPieces base xs)*g⁻¹
    rw [turn_val,ih]; group

private def piecesStep : Move → List Piece × List Piece → List Piece × List Piece
  | .m0,(a,b) => (invert a,b)
  | .m1,(a,b) => (a,invert b)
  | .m2,(a,b) => (a++b,b)
  | .m3,(a,b) => (a++invert b,b)
  | .m4,(a,b) => (a,b++a)
  | .m5,(a,b) => (a,b++invert a)
  | .m6,(a,b) => (a.map (turn X),b)
  | .m7,(a,b) => (a.map (turn X⁻¹),b)
  | .m8,(a,b) => (a.map (turn Y),b)
  | .m9,(a,b) => (a.map (turn Y⁻¹),b)
  | .m10,(a,b) => (a,b.map (turn X))
  | .m11,(a,b) => (a,b.map (turn X⁻¹))
  | .m12,(a,b) => (a,b.map (turn Y))
  | .m13,(a,b) => (a,b.map (turn Y⁻¹))

private def readPair (base : GroupState) (p : List Piece × List Piece) :=
  (readPieces base p.1,readPieces base p.2)

private theorem read_append (base : GroupState) (xs ys : List Piece) :
    readPieces base (xs++ys) = readPieces base xs * readPieces base ys := by simp [readPieces]

private theorem step_sound (base : GroupState) (p : List Piece × List Piece) (m : Move) :
    readPair base (piecesStep m p) = groupStep m (readPair base p) := by
  obtain ⟨a,b⟩ := p
  cases m <;> simp [readPair,piecesStep,groupStep,read_invert,read_turn,read_append,Verify.X,Verify.Y]

/-- The pair counts first-source factors and all factors, respectively. -/
def counts (xs : List Piece) : ℕ × ℕ := (xs.countP Piece.first,xs.length)
private theorem count_turn (g : F) (xs : List Piece) : counts (xs.map (turn g)) = counts xs := by
  simp [counts,List.countP_map,Function.comp_def,turn]
private theorem count_invert (xs : List Piece) : counts (invert xs) = counts xs := by
  simp [counts,invert,List.countP_map,Function.comp_def,flip]
private theorem count_append (xs ys : List Piece) : counts (xs++ys) = counts xs + counts ys := by
  simp [counts,Prod.add_def]

private def sizes (p : List Piece × List Piece) := (counts p.1,counts p.2)
private abbrev Sizes := (ℕ × ℕ) × (ℕ × ℕ)
private def tally : List Bool → Sizes → Sizes
  | [],p => p
  | true::t,(a,b) => tally t (a+b,b)
  | false::t,(a,b) => tally t (a,b+a)

private theorem expand_run (base : GroupState) (ms : List Move) (p : List Piece × List Piece) :
    ∃ q, readPair base q = groupRun ms (readPair base p) ∧ sizes q = tally (trace ms) (sizes p) := by
  induction ms generalizing p with
  | nil => exact ⟨p,rfl,rfl⟩
  | cons m ms ih =>
    obtain ⟨q,eq,cnt⟩ := ih (piecesStep m p)
    refine ⟨q,by rwa [step_sound] at eq,?_⟩
    rw [cnt]
    obtain ⟨a,b⟩ := p
    cases m <;> simp [sizes,piecesStep,trace,tally,count_turn,count_invert,count_append]

private theorem term_odd (br : Branch) (p : Piece) : ex (term (state (at28 br)) p) % 2 = 1 := by
  rcases p with ⟨i,s,g⟩
  have h : ex (if i then (state (at28 br)).1 else (state (at28 br)).2) % 2 = 1 := by
    cases br <;> cases i <;> decide +kernel
  cases s <;> simp only [term,Bool.false_eq_true,↓reduceIte,ex_conj,ex_inv] <;> omega

private theorem read_parity (br : Branch) (xs : List Piece) :
    ex (readPieces (state (at28 br)) xs) % 2 = (xs.length : ℤ) % 2 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change ex (term _ x * readPieces _ xs) % 2 = _
    rw [ex_mul,List.length_cons,Nat.cast_add_one]
    have hx := term_odd br x
    omega

private theorem not_one_each (br : Branch) (xs : List Piece) (hc : counts xs = (1,2)) :
    readPieces (state (at28 br)) xs ∉ fNormal := by
  have len := congrArg Prod.snd hc
  change xs.length = 2 at len
  rcases xs with _|⟨a,xs⟩ <;> simp_all
  rcases xs with _|⟨b,xs⟩ <;> simp_all
  rcases a with ⟨i,s,c⟩; rcases b with ⟨j,t,d⟩
  cases i <;> cases j <;> simp [counts] at hc
  · intro mem
    simp only [readPieces,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at mem
    have swap {x y : F} (hm : x*y ∈ fNormal) : y*x ∈ fNormal := by
      have h : fPi (x*y) = 1 := (QuotientGroup.eq_one_iff _).mpr hm
      have k : fPi (y*x) = 1 := by rw [map_mul] at *; exact mul_eq_one_comm.mp h
      exact (QuotientGroup.eq_one_iff _).mp k
    exact AlignedLength.no_framed_return br d c t s (swap mem)
  · intro mem
    simp only [readPieces,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at mem
    exact AlignedLength.no_framed_return br c d s t mem

/-- Every putative three-write return gives an oriented four-boundary
relation. The single-source boundary is from the first row for AAA and the
second row for BBA. Conjugations and inversions are unrestricted. -/
theorem four_factors (br : Branch) (ms : List Move) (three : aCount ms+bCount ms = 3)
    (hit : (groupRun ms (state (at28 br))).1 ∈ fNormal) :
    ∃ xs : List Piece, (xs.map (fun p => fPi (term (state (at28 br)) p))).prod = 1 ∧
      ((trace ms = [true,true,true] ∧ counts xs = (1,4)) ∨
       (trace ms = [false,false,true] ∧ counts xs = (3,4))) := by
  let base := state (at28 br)
  let seed : List Piece × List Piece := ([⟨true,false,1⟩],[⟨false,false,1⟩])
  have startEq : readPair base seed = base := by simp [seed,readPair,readPieces,term]
  obtain ⟨q,hq,hc⟩ := expand_run base ms seed
  rw [startEq] at hq
  have rowEq := congrArg Prod.fst hq
  change readPieces base q.1 = _ at rowEq
  have back : readPieces base q.1 ∈ fNormal := rowEq ▸ hit
  have zero := RepairFrame.normal_x back
  have even := read_parity br q.1
  change ex (readPieces base q.1) % 2 = _ at even
  rw [zero] at even
  refine ⟨q.1,?_,?_⟩
  · have eq : fPi (readPieces base q.1) = 1 := (QuotientGroup.eq_one_iff _).mpr back
    simpa only [readPieces,map_list_prod,List.map_map,Function.comp_def] using eq
  have size := congrArg Prod.fst hc
  change counts q.1 = (tally (trace ms) ((1,1),(0,1))).1 at size
  have len := (trace_length ms).trans three
  obtain ⟨i,j,k,ht⟩ := List.length_eq_three.mp len
  rw [ht] at size ⊢
  have n := congrArg Prod.snd size
  change q.1.length = _ at n
  have noPair : counts q.1 ≠ (1,2) := fun pair => not_one_each br q.1 pair back
  cases i <;> cases j <;> cases k <;> simp_all [tally,Prod.add_def]

/-- The remaining hypothesis is discharged by the planar strip argument
and finite check in the research note. It is explicit here. -/
theorem four_lower_bound_of_no_diagram_relation (br : Branch)
    (noRel : ∀ xs : List Piece, counts xs = (1,4) ∨ counts xs = (3,4) →
      (xs.map (fun p => fPi (term (state (at28 br)) p))).prod ≠ 1)
    (ms : List Move) (hit : (groupRun ms (state (at28 br))).1 ∈ fNormal) :
    4 ≤ aCount ms+bCount ms := by
  have lo := AlignedLength.after28_needs_three br ms hit
  by_contra! small
  obtain ⟨xs,eq,h⟩ := four_factors br ms (by omega) hit
  exact noRel xs (h.imp And.right And.right) eq

theorem five_write_return (br : Branch) :
    ∃ ms, aCount ms + bCount ms = 5 ∧ groupRun ms (state (at28 br)) = (f,r) := by
  refine ⟨Class31Route.undo (at28 br),by cases br <;> decide +kernel,Class31Route.undoRun ..⟩

open Lean in
run_cmd do
  for n in [``positive_spellings,``no_mixed_layout,``four_factors,
      ``four_lower_bound_of_no_diagram_relation,``five_write_return] do
    let axs ← Lean.collectAxioms n
    unless axs.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"unexpected axioms for {n}: {axs}"
    logInfo m!"{n}: {axs}"

end AK3.Lift.ThreeWrites
