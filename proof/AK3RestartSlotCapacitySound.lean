import AK3RestartSlotLineSound
import AK3RestartSlotOffsetSound
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup

namespace AK3.RestartSlots

def slotValue (side : Nat) (f : Nat → Int) (a : Nat) : Int :=
  bandPhase side a + f (bandLine side a)

/-- Distinct representative bands on the same actual quotient line have distinct ports. -/
def Separated (m side : Nat) (rs : List Nat) (line : Nat → Nat) (f : Nat → Int) : Prop :=
  ∀ a ∈ rs, ∀ b ∈ rs, a ≠ b → line (bandLine side a) = line (bandLine side b) →
    ¬ Int.ModEq (m : Int) (slotValue side f a) (slotValue side f b)

private theorem val_nonneg (m : Nat) (hm : 0 < m) (z : Int) :
    0 ≤ z % (m : Int) := Int.emod_nonneg z (by omega)

private def residueFin (m : Nat) (hm : 0 < m) (z : Int) : Fin m :=
  ⟨(z % (m : Int)).toNat, by
    have h := Int.emod_lt_of_pos z (show (0 : Int) < m by omega)
    have hn := val_nonneg m hm z
    omega⟩

private theorem residueFin_eq {m : Nat} (hm : 0 < m) {a b : Int}
    (h : residueFin m hm a = residueFin m hm b) :
    Int.ModEq (m : Int) a b := by
  have h' := congrArg Fin.val h
  change (a % (m : Int)).toNat = (b % (m : Int)).toNat at h'
  change a % (m : Int) = b % (m : Int)
  have ha := val_nonneg m hm a
  have hb := val_nonneg m hm b
  omega

theorem capacityOK_sound (m side : Nat) (hm : 0 < m) (rs : List Nat) (ls : Array Nat)
    (line : Nat → Nat) (f : Nat → Int) (hn : rs.Nodup)
    (hb : ∀ e ∈ rs, bandLine side e < 6) (hv : LineValid line ls)
    (hs : Separated m side rs line f) : capacityOK m side rs ls = true := by
  unfold capacityOK
  apply List.all_eq_true.mpr
  intro a _
  let p : Nat → Bool := fun b => lineId ls (bandLine side b) == a
  let ds : List Nat := rs.filter p
  let val : Nat → Fin m := fun e => residueFin m hm (slotValue side f e)
  have hd : ds.Nodup := hn.filter _
  have hp : (ds.map val).Nodup := hd.map_on (by
    intro x hx y hy he
    obtain ⟨hx,hxp⟩ := List.mem_filter.mp hx
    obtain ⟨hy,hyp⟩ := List.mem_filter.mp hy
    have xp : lineId ls (bandLine side x) = a := beq_iff_eq.mp hxp
    have yp : lineId ls (bandLine side y) = a := beq_iff_eq.mp hyp
    have ep := hv _ (hb x hx) _ (hb y hy) (xp.trans yp.symm)
    by_contra hne
    exact hs x hx y hy hne ep (residueFin_eq hm he))
  have hw : ds.length ≤ m := by
    simpa only [List.length_map,Fintype.card_fin] using hp.length_le_card
  exact decide_eq_true hw

private theorem collision_forces_equal {m side a b : Nat} {f : Nat → Int}
    {os : Array (Nat × Int)} (hp : PotentialValid m f os)
    (ha : bandLine side a < 6) (hb : bandLine side b < 6)
    (eqRank : (potential os (bandLine side a)).1 = (potential os (bandLine side b)).1)
    (hz : (bandPhase side a + (potential os (bandLine side a)).2 -
      bandPhase side b - (potential os (bandLine side b)).2) % (m : Int) = 0) :
    Int.ModEq (m : Int) (slotValue side f a) (slotValue side f b) := by
  let x := bandLine side a
  let y := bandLine side b
  let qa := bandPhase side a
  let qb := bandPhase side b
  let oa := (potential os x).2
  let ob := (potential os y).2
  let r := (potential os y).1
  have hxa := (hp x ha).add_left qa
  have hyb := (hp y hb).add_left qb
  rw [eqRank] at hxa
  have hd := hxa.sub hyb
  have hc : qa + (f r + oa) - (qb + (f r + ob)) = qa + oa - qb - ob := by
    omega
  rw [hc] at hd
  have hzero : Int.ModEq (m : Int) (qa + oa - qb - ob) 0 := by
    change (qa + oa - qb - ob) % (m : Int) = 0 % (m : Int)
    simpa only [Int.zero_emod] using hz
  have hv := (hd.trans hzero).add_right (qb + f y)
  rw [show (qa + f x) - (qb + f y) + (qb + f y) = qa + f x by omega,zero_add] at hv
  exact hv

theorem hasNoForcedCollision_sound (m side : Nat) (rs : List Nat) (ls : Array Nat)
    (line : Nat → Nat) (f : Nat → Int) (os : Array (Nat × Int))
    (hb : ∀ e ∈ rs, bandLine side e < 6) (hv : LineValid line ls)
    (hs : Separated m side rs line f) (hp : PotentialValid m f os) :
    hasNoForcedCollision m side rs ls os = true := by
  unfold hasNoForcedCollision
  apply List.all_eq_true.mpr
  intro a ha
  apply List.all_eq_true.mpr
  intro b hb'
  by_cases hab : b ≤ a
  · simp [hab]
  · let x := bandLine side a
    let y := bandLine side b
    by_cases hl : lineId ls x = lineId ls y
    · by_cases hr : (potential os x).1 = (potential os y).1
      · have dne : a ≠ b := by omega
        have he := hv x (hb a ha) y (hb b hb') hl
        have hnon : (bandPhase side a + (potential os x).2 -
                bandPhase side b - (potential os y).2) % (m : Int) ≠ 0 := by
          intro hzero
          exact hs a ha b hb' dne he (collision_forces_equal hp (hb a ha) (hb b hb') hr hzero)
        simp [hab]
        exact Or.inr (Or.inr hnon)
      · simp [hab]
        exact Or.inr (Or.inl hr)
    · simp [hab]
      exact Or.inl hl

theorem slotPass_sound (m side : Nat) (hm : 0 < m) (rs : List Nat) (ls : Array Nat)
    (es : List OffsetEq) (line : Nat → Nat) (f : Nat → Int) (hn : rs.Nodup)
    (hb : ∀ e ∈ rs, bandLine side e < 6) (hv : LineValid line ls)
    (hs : Separated m side rs line f) (he : ∀ e ∈ es, InBounds e ∧ OffsetHolds m f e) :
    slotPass m side rs ls es = true := by
  have hc := capacityOK_sound m side hm rs ls line f hn hb hv hs
  obtain ⟨t,ht,_,hvalid⟩ := solveOffsets_sound m f es he
  have hn := hasNoForcedCollision_sound m side rs ls line f t hb hv hs hvalid
  simp [slotPass,hc,ht,hn]

open Lean in
run_cmd do
  for n in [``capacityOK_sound,``hasNoForcedCollision_sound,``slotPass_sound] do
    let used ← Lean.collectAxioms n
    unless used.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartSlots
