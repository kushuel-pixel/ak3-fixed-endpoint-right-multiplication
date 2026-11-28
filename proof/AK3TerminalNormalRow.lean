import AK3TerminalNormalFuel
import AK3TerminalCyclicUnified

namespace AK3.Terminal.Normalize
open AK3.Class31Orbit (fQuot fPi fx fy)
open AK3.WeightedExit.BrittonSpelling (Segment eval cyclicOK)
open AK3.WeightedExit.HNNBinding (quotient quotient_y_pow cyclic_length_invariant)
open AK3.LeadingN (height height_conj)
open AK3.RestartExit (degree xY)
open AK3.Terminal.Cyclic (Gate ht_mul ht_inv exhibited_positive exhibited_negative)

def signSum : List Segment → ℤ
  | [] => 0
  | p::s => (if p.1 then 1 else -1)+signSum s

private theorem y_height (n : ℤ) : height degree (fy^n)=0 := by
  have h : degree fy=1 := rfl
  unfold height
  rw [degree.map_zpow,h,one_zpow]
  rfl

private theorem stable_height (b : Bool) : height degree (stable b)=if b then 1 else -1 := by
  have h : height degree fx=1 := by simpa [xY] using AK3.RawCN.xy_height 0
  cases b <;> simp [stable,ht_inv,h]

theorem eval_height (s : List Segment) : height degree (eval s)=signSum s := by
  induction s with
  | nil => rfl
  | cons p s ih => rw [eval_cons,ht_mul,ht_mul,stable_height,y_height,add_zero,ih]; rfl

theorem normal_height (w : List Letter) :
    height degree (fPi (FreeGroup.mk w))=signSum (normalize w).2.2 := by
  rw [(normalize_exact w).1,height_conj]
  change height degree (fy^(normalize w).2.1*eval (normalize w).2.2)=_
  rw [ht_mul,y_height,zero_add,eval_height]

theorem y_pow_identity (n : ℤ) : (fy^n=1) ↔ n=0 := by
  constructor
  · intro h
    have g := congrArg quotient h
    rw [quotient_y_pow,map_one,←map_one HNNExtension.of] at g
    exact congrArg Multiplicative.toAdd (HNNExtension.of_injective AK3.WeightedExit.HNNBinding.phi g)
  · rintro rfl
    exact zpow_zero _

theorem normalized_identity (w : List Letter) :
    fPi (FreeGroup.mk w)=1 ↔ (normalize w).2.2=[] ∧ (normalize w).2.1=0 := by
  let r := normalize w
  have h := (normalize_exact w).1
  change fPi (FreeGroup.mk w)=anchorEval r.1*interp r.2*(anchorEval r.1)⁻¹ at h
  have same : fPi (FreeGroup.mk w)=1 ↔ interp r.2=1 := by
    rw [h]
    constructor
    · intro hh
      calc
        interp r.2 = (anchorEval r.1)⁻¹*(anchorEval r.1*interp r.2*(anchorEval r.1)⁻¹)*anchorEval r.1 := by group
        _ = 1 := by rw [hh]; group
    · intro hh
      rw [hh]
      group
  change fPi (FreeGroup.mk w)=1 ↔ r.2.2=[] ∧ r.2.1=0
  rw [same]
  by_cases hn : r.2.2=[]
  · have z : interp r.2=fy^r.2.1 := by unfold interp; rw [hn]; exact mul_one _
    rw [z,y_pow_identity]
    simp [hn]
  · have hd : Done r.2 := (normalize_exact w).2
    have z : interp r.2=eval r.2.2 := by unfold interp; rw [hd.2 hn,zpow_zero,one_mul]
    constructor
    · intro ii
      have e : eval r.2.2=1*eval []*1⁻¹ := by rw [←z,ii]; simp [eval]
      have ll := cyclic_length_invariant r.2.2 [] hd.1 rfl ⟨1,e⟩
      exact (hn (List.length_eq_zero_iff.mp ll)).elim
    · exact fun ⟨hh,_⟩ => (hn hh).elim

private theorem inverse_word (w : List Letter) :
    fPi (FreeGroup.mk (FreeGroup.invRev w))=(fPi (FreeGroup.mk w))⁻¹ := by
  rw [←FreeGroup.inv_mk,map_inv]

private theorem shape (w : List Letter) (h : signSum (normalize w).2.2≠0) :
    fPi (FreeGroup.mk w)=anchorEval (normalize w).1*eval (normalize w).2.2*(anchorEval (normalize w).1)⁻¹ := by
  have p := normalize_exact w
  have he : (normalize w).2.2≠[] := by intro e; apply h; rw [e]; rfl
  have eq : interp (normalize w).2=eval (normalize w).2.2 := by
    unfold interp
    rw [p.2.2 he,zpow_zero,one_mul]
  exact p.1.trans (by rw [eq])

def gateB (m : ℕ) (s : List Segment) : Bool :=
  decide (s.length=m ∧ Affine.D m ∣ Affine.sum (s.map Prod.snd))

theorem gateB_spec (m : ℕ) (s : List Segment) :
    gateB m s=true ↔ Gate m s := by simp [gateB,Gate]

/-- The actual executable test for one raw row. Negative height is normalized
    on the literal inverse spelling. No classical search constructs a spelling. -/
def rowB (w : List Letter) : Bool :=
  let r := normalize w
  let h := signSum r.2.2
  if h=0 then r.2.2.isEmpty && decide (r.2.1=0)
  else if 0<h then gateB h.natAbs r.2.2
  else gateB h.natAbs (normalize (FreeGroup.invRev w)).2.2

theorem rowB_spec (w : List Letter) : rowB w=true ↔ RowGood degree fx (fPi (FreeGroup.mk w)) := by
  have h := normal_height w
  unfold rowB
  dsimp only
  by_cases hz : signSum (normalize w).2.2=0
  · rw [ite_eq_left hz,zero_rowGood _ (h.trans hz),normalized_identity]
    simp
  · rw [ite_eq_right hz]
    by_cases hp : 0<signSum (normalize w).2.2
    · rw [ite_eq_left hp,gateB_spec,←h]
      exact (exhibited_positive _ _ _ (shape w hz) (normalize_exact w).2.1 (h.symm ▸ hp)).symm
    · rw [ite_eq_right hp,gateB_spec,←h]
      have hn : height degree (fPi (FreeGroup.mk w))<0 := by rw [h]; omega
      have hne : signSum (normalize (FreeGroup.invRev w)).2.2≠0 := by
        rw [←normal_height,inverse_word,ht_inv]
        omega
      have form := shape (FreeGroup.invRev w) hne
      rw [inverse_word] at form
      exact (exhibited_negative _ _ _ form (normalize_exact (FreeGroup.invRev w)).2.1 hn).symm

open Lean in
run_cmd do
  for d in [``normal_height,``normalized_identity,``gateB_spec,``rowB_spec] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"

end AK3.Terminal.Normalize
