import AK3TerminalAffineRows
import AK3YSeamTarget

namespace AK3.Terminal.Cyclic
open AK3.Class31Orbit (fQuot fx fy)
open AK3.LeadingN (height height_conj)
open AK3.RestartExit (degree xY)
open AK3.WeightedExit.BrittonSpelling (Segment eval factor cyclicOK)
noncomputable section

theorem ht_mul (a b : fQuot) : height degree (a*b)=height degree a+height degree b :=
  congrArg Multiplicative.toAdd (degree.map_mul a b)
theorem ht_inv (a : fQuot) : height degree a⁻¹= -height degree a :=
  congrArg Multiplicative.toAdd (degree.map_inv a)

private theorem factor_height (p : Segment) : height degree (factor p)=(if p.1 then 1 else -1) := by
  have hx : height degree fx=1 := by simpa [xY] using AK3.RawCN.xy_height 0
  have hy : degree fy=1 := rfl
  have hp : height degree (fy^p.2)=0 := by
    unfold height
    rw [degree.map_zpow,hy,one_zpow]
    rfl
  rcases p with ⟨sg,k⟩
  cases sg <;> simp [factor,ht_mul,ht_inv,hx,hp]

theorem eval_height_upper (s : List Segment) : height degree (eval s)≤s.length := by
  induction s with
  | nil => simp [eval,height]
  | cons a t ih =>
    change height degree (factor a*eval t)≤((a::t).length:ℤ)
    rw [ht_mul,factor_height,List.length_cons]
    split <;> omega

theorem positive_of_full_height (s : List Segment) (h : height degree (eval s)=(s.length:ℤ)) :
    ∀ a∈s, a.1=true := by
  induction s with
  | nil => simp
  | cons a t ih =>
    change height degree (factor a*eval t) = ((a::t).length:ℤ) at h
    rw [ht_mul,factor_height,List.length_cons] at h
    have upper := eval_height_upper t
    have ha : a.1=true := by
      by_contra hnot
      rw [ite_eq_right hnot] at h
      omega
    have ht : height degree (eval t)=(t.length:ℤ) := by rw [ite_eq_left ha] at h; omega
    intro b hb
    rcases List.mem_cons.mp hb with rfl|inTail
    · exact ha
    · exact ih ht _ inTail

theorem positive_eval (s : List Segment) (h : ∀ a∈s, a.1=true) :
    eval s=Affine.word (s.map Prod.snd) := by
  induction s with
  | nil => rfl
  | cons a t ih =>
    have ha := h a (List.mem_cons_self ..)
    have ht := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    change factor a*eval t=xY a.2*Affine.word (t.map Prod.snd)
    rw [ht]
    simp [factor,ha,xY]

def Gate (m : ℕ) (s : List Segment) : Prop :=
  s.length=m ∧ Affine.D m∣Affine.sum (s.map Prod.snd)

/-- A given positive-height cyclic spelling passes the row test precisely
at its mandatory length, and then precisely at the affine modulus. Its
letters are proved positive from the height equality, not assumed so. -/
theorem exhibited_positive (w c : fQuot) (s : List Segment)
    (hw : w=c*eval s*c⁻¹) (hs : cyclicOK s=true) (hh : 0<height degree w) :
    RowGood degree fx w ↔ Gate (height degree w).natAbs s := by
  have heightSame : height degree w=height degree (eval s) := by
    rw [hw,height_conj]
  have bridge (hLen : s.length=(height degree w).natAbs) :
      RowGood degree fx w ↔ Affine.D (height degree w).natAbs∣Affine.sum (s.map Prod.snd) := by
    have he : height degree (eval s)=(s.length:ℤ) := by
      rw [←heightSame,hLen,Int.natAbs_of_nonneg (Int.le_of_lt hh)]
    have hp := positive_eval s (positive_of_full_height s he)
    have p : 0<(s.map Prod.snd).length := by rw [List.length_map,hLen]; omega
    have q := Affine.word_row_iff (s.map Prod.snd) p
    rw [List.length_map,hLen] at q
    calc
      RowGood degree fx w ↔ RowGood degree fx (eval s) := by rw [hw,Affine.row_conj_iff]
      _ ↔ _ := by rw [←hp] at q; exact q
  constructor
  · intro hGood
    obtain ⟨a,ha⟩ := hGood
    obtain ⟨t,b,ht,hWord,hSize⟩ := AK3.YSeam.target_power_spelling 0 (height degree w)
    have hx : xY 0=fx := by simp [xY]
    rw [hx] at hWord
    have rel : eval s=(c⁻¹*a*b)*eval t*(c⁻¹*a*b)⁻¹ := by
      calc
        _ = c⁻¹*(c*eval s*c⁻¹)*c := by group
        _ = _ := by
          rw [←hw]
          conv_lhs => rw [ha,hWord]
          group
    have eq := (AK3.WeightedExit.HNNBinding.cyclic_length_invariant s t hs ht ⟨_,rel⟩).trans hSize
    exact ⟨eq,(bridge eq).mp ⟨a,ha⟩⟩
  · rintro ⟨eq,pass⟩
    exact (bridge eq).mpr pass

end
open Lean in
run_cmd do
  for d in [``eval_height_upper,``positive_of_full_height,``positive_eval,``exhibited_positive] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"

end AK3.Terminal.Cyclic
