import AK3YBoundaryRun

namespace AK3.YBoundary
open AK3.Class31Orbit (fQuot fy)
open AK3.WeightedExit (r)
open AK3.YSeam (Slot good)
open AK3.WeightedExit.BrittonSpelling (eval)
noncomputable section

/-- A chosen reduced spelling of the actual relative element. It must have
at least one stable letter; the pure y-power case is handled separately. -/
structure Relative where
  first : Bool
  last : Bool
  inner : Run first last
  pref : ℤ
  suff : ℤ

namespace Relative
def value (d : Relative) : fQuot := d.inner.spell d.pref d.suff

def Good (d : Relative) : Prop :=
  d.inner.Good ∧ leftOK d.first d.pref ∧ rightOK d.last d.suff
end Relative

def seedRun (p : Bool) : Run true false :=
  if p then .more 0 (.more (a:=true) (-5) (.one false))
  else .more 5 (.more (a:=false) 0 (.one false))

theorem seed_run_good (p : Bool) : (seedRun p).Good := by
  cases p <;> simp [seedRun,Run.Good,follows,AK3.WeightedExit.BrittonSpelling.allowed]

theorem seed_run_size (p : Bool) : (seedRun p).size=3 := by cases p <;> rfl

theorem seed_run_exact (p : Bool) :
    (seedRun p).spell (lead p) (tail p)=(if p then r else r⁻¹) := by
  have h : (seedRun p).pack (tail p)=seedSeg p := by cases p <;> rfl
  have hz := seedSeg_exact p
  rw [←h,Run.pack_eval,←mul_assoc] at hz
  exact hz

structure Piece where
  last : Bool
  inner : Run true last
  gap : ℤ

namespace Piece
def value (p : Piece) : fQuot := p.inner.core*fy^p.gap
def Good (p : Piece) : Prop := p.inner.Good ∧ follows p.last p.gap true
end Piece

def emit (d : Relative) (a b : Slot) : Piece :=
  if a.mate then
    if b.mate then ⟨false,seedRun a.pos,tail a.pos+lead b.pos⟩
    else ⟨!d.first,(seedRun a.pos).link (tail a.pos-d.suff) d.inner.reverse,-d.pref+lead b.pos⟩
  else
    if b.mate then ⟨d.last,(seedRun a.pos).link (tail a.pos+d.pref) d.inner,d.suff+lead b.pos⟩
    else ⟨false,seedRun a.pos,tail a.pos+lead b.pos⟩

def toggle (d : Relative) (a : Slot) : fQuot := if a.mate then d.value else 1
def front (d : Relative) (a : Slot) : fQuot := toggle d a * fy^(lead a.pos)
def suffix (d : Relative) (a : Slot) : fQuot :=
  (seedRun a.pos).core * fy^(tail a.pos) * (toggle d a)⁻¹

def slotValue (d : Relative) (a : Slot) : fQuot :=
  let v := if a.pos then r else r⁻¹
  toggle d a*v*(toggle d a)⁻¹

theorem slot_factor (d : Relative) (a : Slot) : front d a * suffix d a=slotValue d a := by
  have h := seed_run_exact a.pos
  unfold Run.spell at h
  unfold front suffix slotValue
  rw [←h]
  group

private theorem emit_same (d : Relative) (a b : Slot) (h : a.mate=b.mate) :
    emit d a b = ⟨false,seedRun a.pos,tail a.pos+lead b.pos⟩ := by
  unfold emit
  rw [h]
  cases b.mate <;> rfl

theorem emit_good (d : Relative) (hd : d.Good) (a b : Slot) (hab : good a b) :
    (emit d a b).Good := by
  by_cases h : a.mate=b.mate
  · rw [emit_same d a b h]
    obtain eq | eq := hab
    · exact False.elim (eq h)
    · exact ⟨seed_run_good a.pos,by
        change follows false (tail a.pos+lead b.pos) true
        rw [←eq]
        exact seed_self_seam a.pos⟩
  · cases ha : a.mate <;> cases hb : b.mate
    · exact False.elim (h (ha.trans hb.symm))
    · have ah := four_seams d.first d.last a.pos d.pref d.suff hd.2.1 hd.2.2
      have bh := four_seams d.first d.last b.pos d.pref d.suff hd.2.1 hd.2.2
      simp only [emit,ha,hb,ite_true,ite_false,Bool.false_eq_true]
      exact ⟨Run.good_link _ _ _ (seed_run_good _) ah.1 hd.1,bh.2.1⟩
    · have ah := four_seams d.first d.last a.pos d.pref d.suff hd.2.1 hd.2.2
      have bh := four_seams d.first d.last b.pos d.pref d.suff hd.2.1 hd.2.2
      simp only [emit,ha,hb,ite_true,ite_false,Bool.false_eq_true]
      exact ⟨Run.good_link _ _ _ (seed_run_good _) ah.2.2.1 (Run.good_reverse _ hd.1),bh.2.2.2⟩
    · exact False.elim (h (ha.trans hb.symm))

theorem emit_eval (d : Relative) (a b : Slot) :
    (emit d a b).value=suffix d a*front d b := by
  rcases a with ⟨am,ap⟩
  rcases b with ⟨bm,bp⟩
  cases am <;> cases bm
  · change (seedRun ap).core*fy^(tail ap+lead bp)=_
    simp only [suffix,front,toggle,ite_false,Bool.false_eq_true,inv_one,mul_one,one_mul,zpow_add]
    group
  · change ((seedRun ap).link (tail ap+d.pref) d.inner).core*fy^(d.suff+lead bp)=_
    simp only [suffix,front,toggle,ite_false,ite_true,Bool.false_eq_true,inv_one,mul_one,Run.core_link,zpow_add]
    unfold Relative.value Run.spell
    group
  · change ((seedRun ap).link (tail ap-d.suff) d.inner.reverse).core*fy^(-d.pref+lead bp)=_
    simp only [suffix,front,toggle,ite_false,ite_true,Bool.false_eq_true,one_mul,Run.core_link,
      Run.core_reverse,zpow_sub,zpow_add,zpow_neg]
    unfold Relative.value Run.spell
    group
  · change (seedRun ap).core*fy^(tail ap+lead bp)=_
    simp only [suffix,front,toggle,ite_true,zpow_add]
    group

def crossed (a b : Slot) : ℕ := if a.mate=b.mate then 0 else 1

theorem emit_size (d : Relative) (a b : Slot) :
    (emit d a b).inner.size=3+crossed a b*d.inner.size := by
  rcases a with ⟨am,ap⟩
  rcases b with ⟨bm,bp⟩
  cases am <;> cases bm <;>
    simp [emit,crossed,Run.size_link,Run.size_reverse,seed_run_size]

end
open Lean in
run_cmd do
  for d in [``seed_run_exact,``slot_factor,``emit_good,``emit_eval,``emit_size] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"

end AK3.YBoundary
