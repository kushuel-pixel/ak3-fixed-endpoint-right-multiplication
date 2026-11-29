import AK3LiftFirstExcursion

/-! Exact unbounded one-row blocks and their use at the fixed AK(3) endpoint. -/
namespace AK3.Lift.RowBlocks
open Verify.AtomicSemantics AK3.Lift.DeepReturn
open AK3.Class31Entry (Reach reach_trans)

abbrev rowNormal (v : F) := Subgroup.normalClosure ({v} : Set F)
abbrev rowProjection (v : F) := QuotientGroup.mk' (rowNormal v)

/-- In the quotient killing the fixed row, the two moving words agree up to
conjugation and a choice of orientation. -/
def Matches (v u w : F) : Prop :=
  ∃ neg : Bool, IsConj (rowProjection v (Class31Entry.flip u neg)) (rowProjection v w)

theorem matches_of_signed_conj (v : F) {u w : F}
    (h : ∃ neg, IsConj (Class31Entry.flip u neg) w) : Matches v u w := by
  obtain ⟨neg,h⟩ := h
  exact ⟨neg,(rowProjection v).map_isConj h⟩

/-- These instructions touch only the moving row. -/
inductive RowMove where
  | invert | add | subtract | conj (letter : Letter)

def rowStep (v u : F) : RowMove → F
  | .invert => u⁻¹
  | .add => u*v
  | .subtract => u*v⁻¹
  | .conj l => FreeGroup.mk [l] * u * (FreeGroup.mk [l])⁻¹

def Block (v : F) : F → F → Prop :=
  Relation.ReflTransGen (fun u w => ∃ m, rowStep v u m = w)

private theorem atom (v u : F) (m : RowMove) : Block v u (rowStep v u m) :=
  .single ⟨m,rfl⟩

private theorem turn (v u g : F) : Block v u (g*u*g⁻¹) := by
  have aux (ls : List Letter) : Block v u (FreeGroup.mk ls * u * (FreeGroup.mk ls)⁻¹) := by
    induction ls with
    | nil =>
      change Block v u (1*u*1⁻¹)
      simp only [one_mul,inv_one,mul_one]; exact .refl
    | cons l ls ih =>
      have h : Block v u (rowStep v (FreeGroup.mk ls * u * (FreeGroup.mk ls)⁻¹) (.conj l)) :=
        ih.trans (atom v _ (.conj l))
      have eq : FreeGroup.mk (l::ls) = FreeGroup.mk [l] * FreeGroup.mk ls := rfl
      rw [eq]
      simpa only [rowStep,mul_inv_rev,mul_assoc] using h
  simpa only [FreeGroup.mk_toWord] using aux g.toWord

private theorem append_normal {v u w n : F} (h : Block v u w) (hn : n ∈ rowNormal v) :
    Block v u (w*n) := by
  have write {a b : F} (ha : Block v u a) (hb : b ∈ Group.conjugatesOfSet ({v} : Set F))
      (neg : Bool) : Block v u (a * Class31Entry.flip b neg) := by
    obtain ⟨c,hc,conj⟩ := Group.mem_conjugatesOfSet_iff.mp hb
    have hc' : c = v := Set.mem_singleton_iff.mp hc
    subst c
    obtain ⟨g,rfl⟩ := isConj_iff.mp conj
    have mid := ha.trans (turn v a g⁻¹)
    cases neg
    · have h : Block v u (g * ((g⁻¹*a*(g⁻¹)⁻¹)*v) * g⁻¹) := (mid.trans (atom v _ .add)).trans (turn v _ g)
      simpa [Class31Entry.flip,mul_assoc] using h
    · have h : Block v u (g * ((g⁻¹*a*(g⁻¹)⁻¹)*v⁻¹) * g⁻¹) := (mid.trans (atom v _ .subtract)).trans (turn v _ g)
      simpa [Class31Entry.flip,mul_assoc] using h
  change n ∈ Subgroup.closure (Group.conjugatesOfSet ({v} : Set F)) at hn
  induction hn using Subgroup.closure_induction_right with
  | one => simpa using h
  | mul_right x _ y hy ih => simpa [Class31Entry.flip,mul_assoc] using write ih hy false
  | mul_inv_cancel x _ y hy ih => simpa [Class31Entry.flip,mul_assoc] using write ih hy true

/-- Exact even with arbitrarily many writes and conjugations within a block. -/
theorem block_iff_matches (v u w : F) : Block v u w ↔ Matches v u w := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨false,IsConj.refl _⟩
    | @tail a b _ op ih =>
      obtain ⟨m,rfl⟩ := op
      obtain ⟨neg,conj⟩ := ih
      have hv : rowProjection v v = 1 := (QuotientGroup.eq_one_iff _).mpr
        (Subgroup.subset_normalClosure (Set.mem_singleton v))
      cases m with
      | invert =>
        obtain ⟨z,hz⟩ := isConj_iff.mp conj
        refine ⟨!neg,isConj_iff.mpr ⟨z,?_⟩⟩
        cases neg <;> simpa [rowStep,Class31Entry.flip,mul_assoc] using congrArg Inv.inv hz
      | add => exact ⟨neg,by simpa only [rowStep,map_mul,hv,mul_one] using conj⟩
      | subtract => exact ⟨neg,by simpa only [rowStep,map_mul,map_inv,hv,inv_one,mul_one] using conj⟩
      | conj l =>
        exact ⟨neg,conj.trans (isConj_iff.mpr ⟨rowProjection v (FreeGroup.mk [l]),by simp only [rowStep,map_mul,map_inv]⟩)⟩
  · rintro ⟨neg,h⟩
    obtain ⟨z,hz⟩ := isConj_iff.mp h
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (rowNormal v) z
    let a := g * Class31Entry.flip u neg * g⁻¹
    have eq : rowProjection v a = rowProjection v w := by simpa only [a,map_mul,map_inv] using hz
    have hn : a⁻¹*w ∈ rowNormal v := (QuotientGroup.eq_one_iff _).mp (by
      change rowProjection v (a⁻¹*w) = 1
      rw [map_mul,map_inv,eq,inv_mul_cancel])
    have orient : Block v u (Class31Entry.flip u neg) := by
      cases neg
      · exact .refl
      · exact atom v u .invert
    have aligned : Block v u a := orient.trans (turn v _ g)
    simpa only [← mul_assoc,mul_inv_cancel,one_mul] using append_normal aligned hn

def rowPair (right : Bool) (v u : F) : GroupState :=
  if right then (v,u) else (u,v)

def officialMove (right : Bool) : RowMove → Move
  | .invert => if right then .m1 else .m0
  | .add => if right then .m4 else .m2
  | .subtract => if right then .m5 else .m3
  | .conj l => Terminal.opFor right l

private theorem official_step (right : Bool) (v u : F) (m : RowMove) :
    groupStep (officialMove right m) (rowPair right v u) = rowPair right v (rowStep v u m) := by
  cases m with
  | conj l =>
    rcases l with ⟨i,sgn⟩
    fin_cases i <;> cases sgn <;> cases right <;> rfl
  | _ => cases right <;> rfl

theorem block_to_moves (right : Bool) {v u w : F} (h : Block v u w) :
    ∃ ops : List RowMove, groupRun (ops.map (officialMove right)) (rowPair right v u) = rowPair right v w := by
  induction h with
  | refl => exact ⟨[],rfl⟩
  | tail _ op ih =>
    obtain ⟨m,rfl⟩ := op
    obtain ⟨ops,eq⟩ := ih
    exact ⟨ops++[m],by rw [List.map_append,Class31Route.groupRun_append,eq]; exact official_step ..⟩

/-- One transition can spend any finite number of moves on the chosen row. -/
inductive Change : GroupState → GroupState → Prop where
  | first {v u w : F} : Matches v u w → Change (u,v) (w,v)
  | second {v u w : F} : Matches v u w → Change (v,u) (v,w)

abbrev Chain := Relation.ReflTransGen Change

private theorem change_of_move (m : Move) (s : GroupState) : Change s (groupStep m s) := by
  obtain ⟨a,b⟩ := s
  have left (op : RowMove) := Change.first ((block_iff_matches b a _).mp (atom b a op))
  have right (op : RowMove) := Change.second ((block_iff_matches a b _).mp (atom a b op))
  cases m
  case m0 => exact left .invert
  case m1 => exact right .invert
  case m2 => exact left .add
  case m3 => exact left .subtract
  case m4 => exact right .add
  case m5 => exact right .subtract
  case m6 => exact left (.conj Verify.ReducedWords.xLetter)
  case m7 => exact left (.conj Verify.ReducedWords.XLetter)
  case m8 => exact left (.conj Verify.ReducedWords.yLetter)
  case m9 => exact left (.conj Verify.ReducedWords.YLetter)
  case m10 => exact right (.conj Verify.ReducedWords.xLetter)
  case m11 => exact right (.conj Verify.ReducedWords.XLetter)
  case m12 => exact right (.conj Verify.ReducedWords.yLetter)
  case m13 => exact right (.conj Verify.ReducedWords.YLetter)

/-- If the first word has the same value after every prefix of an official
move list, its second words form a block, including any steps that leave
both words unchanged. -/
theorem block_of_fixed_first_run (ms : List Move) (u v : F)
    (fixed : ∀ i ≤ ms.length, (groupRun (ms.take i) (u,v)).1 = u) :
    Block u v (groupRun ms (u,v)).2 := by
  induction ms generalizing v with
  | nil => exact .refl
  | cons m ms ih =>
    rcases hs : groupStep m (u,v) with ⟨a,b⟩
    have first := fixed 1 (by simp)
    change (groupStep m (u,v)).1 = u at first
    rw [hs] at first
    change a = u at first
    subst a
    have move := change_of_move m (u,v)
    rw [hs] at move
    have step : Block u v b := by
      cases move with
      | first => exact .refl
      | second h => exact (block_iff_matches ..).mpr h
    have rest : ∀ i ≤ ms.length, (groupRun (ms.take i) (u,b)).1 = u := by
      intro i hi
      have h := fixed (i+1) (Nat.succ_le_succ hi)
      simpa only [List.take_succ_cons,groupRun,hs] using h
    rw [groupRun,hs]
    exact step.trans (ih b rest)

theorem reach_iff_chain (s t : GroupState) : Reach s t ↔ Chain s t := by
  constructor
  · rintro ⟨ms,rfl⟩
    induction ms generalizing s with
    | nil => exact .refl
    | cons m ms ih => exact (ih (groupStep m s)).head (change_of_move m s)
  · intro h
    induction h with
    | refl => exact ⟨[],rfl⟩
    | tail _ edge ih =>
      apply reach_trans ih
      cases edge with
      | first test =>
        obtain ⟨ops,eq⟩ := block_to_moves false ((block_iff_matches ..).mpr test)
        exact ⟨_,eq⟩
      | second test =>
        obtain ⟨ops,eq⟩ := block_to_moves true ((block_iff_matches ..).mpr test)
        exact ⟨_,eq⟩

open AK3.SSeven (inputPair targetPair forward_exact backward_exact forwardMoves backwardMoves)

/-- Exact unrestricted question for the original fixed word endpoint,
using the verified route between that endpoint and the short exit. -/
theorem fixed_endpoint_iff_chain :
    (∃ ms, wordRun ms Endpoints.start = inputPair) ↔ Chain (f,r) (f,e) := by
  have back : Reach (f,e) (evalState inputPair) :=
    ⟨backwardMoves,(eval_wordRun backwardMoves targetPair).symm.trans (congrArg evalState backward_exact)⟩
  have forward : Reach (evalState inputPair) (f,e) :=
    ⟨forwardMoves,(eval_wordRun forwardMoves inputPair).symm.trans (congrArg evalState forward_exact)⟩
  rw [← reach_iff_chain]
  constructor
  · rintro ⟨ms,hit⟩
    exact reach_trans ⟨ms,(eval_wordRun ms Endpoints.start).symm.trans (congrArg evalState hit)⟩ forward
  · intro h
    obtain ⟨ms,hit⟩ := reach_trans h back
    apply Exists.intro ms
    rw [Endpoints.exact_iff_errors_one,error_one_iff,eval_wordRun]
    exact hit

/-- Two changes of moving row, with no bound on the lengths of the three blocks. -/
def ThreeBlocks : Prop := ∃ u : F, Block r f u ∧ Block u r e ∧ Block e u f

theorem three_blocks_iff :
    ThreeBlocks ↔ ∃ u : F, Matches r f u ∧ Matches u r e ∧ Matches e u f := by
  simp only [ThreeBlocks,block_iff_matches]

theorem fixed_endpoint_of_three_blocks
    (h : ∃ u : F, Matches r f u ∧ Matches u r e ∧ Matches e u f) :
    ∃ ms, wordRun ms Endpoints.start = inputPair := by
  obtain ⟨u,left,middle,right⟩ := h
  exact fixed_endpoint_iff_chain.mpr
    (((Relation.ReflTransGen.single (Change.first left)).tail (Change.second middle)).tail (Change.first right))

/-- Conjugacy in the quotient persists in any image killing the fixed word. -/
theorem conj_in_image {G : Type*} [Group G] (φ : F →* G) {v u w : F}
    (hv : φ v = 1) (h : IsConj (rowProjection v u) (rowProjection v w)) :
    IsConj (φ u) (φ w) := by
  let lift := QuotientGroup.lift (rowNormal v) φ
    (Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr hv))
  have comp (t : F) : lift (rowProjection v t) = φ t := rfl
  simpa only [comp] using lift.map_isConj h

/-- Any action killing the fixed word sees the same signed conjugacy class
at the ends of a block. -/
theorem matches_in_image {G : Type*} [Group G] (φ : F →* G) {v u w : F}
    (hv : φ v = 1) (h : Matches v u w) : ∃ neg : Bool, IsConj (φ (Class31Entry.flip u neg)) (φ w) := by
  obtain ⟨neg,h⟩ := h
  exact ⟨neg,conj_in_image φ hv h⟩

open FirstExcursion in
theorem middle_word_detected {u : F} (h : Matches u r e) :
    action u ≠ 1 ∧ u ∉ fNormal := by
  have seen : action u ≠ 1 := by
    intro killed
    obtain ⟨neg,conj⟩ := matches_in_image action killed h
    obtain ⟨z,hz⟩ := isConj_iff.mp conj
    have fixed := (fixed_conj z _).mp (hz.symm ▸ e_has_fixed)
    cases neg
    · exact r_no_fixed fixed
    · exact r_no_fixed ((fixed_inv _).mp (by simpa only [Class31Entry.flip,ite_true,map_inv] using fixed))
  exact ⟨seen,fun hu => seen (normal_killed hu)⟩

open Lean in
run_cmd do
  for n in [``block_iff_matches,``block_to_moves,``block_of_fixed_first_run,``reach_iff_chain,``fixed_endpoint_iff_chain,
      ``matches_of_signed_conj,``three_blocks_iff,``fixed_endpoint_of_three_blocks,
      ``conj_in_image,``matches_in_image,``middle_word_detected] do
    let axs ← Lean.collectAxioms n
    unless axs.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"unexpected axioms for {n}: {axs}"
    logInfo m!"{n}: {axs}"

end AK3.Lift.RowBlocks
