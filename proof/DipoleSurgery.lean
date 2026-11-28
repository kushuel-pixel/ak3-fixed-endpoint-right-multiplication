import DipoleGap

namespace AK3.SSeven.FreeCap.Dipole
open Equiv Switch SewnCount BandDeletion BandOverlay Seam CapSchedule ScaffoldBands
variable {D : Type} [Finite D] [DecidableEq D]

def beforeSurgery (ext : Perm D) (l r : List D) (a b : D) : Perm D :=
  ext*(l++[a]).formPerm*(r++[b]).formPerm

omit [Finite D] in
theorem exact_contract_rotation (ext : Perm D) (l r : List D) (a b : D)
    (nd : (l++[a]++r++[b]).Nodup) :
    twist (beforeSurgery ext l r a b) a b =
      ext*(l++[a]++r++[b]).formPerm := by
  have h := split_at_last l r a b nd
  have e : twist (ext*(l++[a]++r++[b]).formPerm) a b =
      beforeSurgery ext l r a b := by
    change (ext*(l++[a]++r++[b]).formPerm)*swap a b=_
    rw [mul_assoc,←show twist (l++[a]++r++[b]).formPerm a b=
        (l++[a]++r++[b]).formPerm*swap a b from rfl,h]
    simp [beforeSurgery,mul_assoc]
  rw [←e,twist_twice]

/-- The same local operation contracts the common band, splits the
merged relator circle into mirrored packets, and suppresses the
paired sides. Its formal input includes the exact cyclic packet
description of the two chosen faces and their corner correspondence. -/
theorem dipole_surgery {A : Type} [AddCommGroup A]
    (ext : Perm D) (l r : List D) (a b : D) (es : List (D×D))
    (boxes : List (List D×List D)) (todo : List (D×D))
    (shape : nested boxes=l++[a]++r++[b])
    (ndShape : (nested boxes).Nodup) (fix : ∀ d∈nested boxes, ext d=d)
    (non : ∀ B∈boxes, B.1≠[] ∧ B.2≠[])
    (ab : a≠b) (sep : ¬ (beforeSurgery ext l r a b).SameCycle a b)
    (nd : (used (es++[(a,b)])).Nodup)
    (z : gap (beforeSurgery ext l r a b) (es++[(a,b)])=0)
    (todoND : (used todo).Nodup) (live : ∀ d∈used todo, d∈used es)
    (localPair : ∀ e∈todo, ∃ B∈boxes, [e.1,e.2].Sublist (packet B) ∧
      ∀ d∈packet B, d∈used es → d=e.1 ∨ d=e.2)
    (after before : D → A) (matched : ∀ e∈todo, before e.2 = -after e.1) :
    let q := ext*pairedRotation boxes
    ∃ final, SplitTrace (twist (beforeSurgery ext l r a b) a b) q ∧
      Suppression q todo es final ∧ gap q final=0 ∧ (used final).Nodup ∧
      (∀ d, d∈used final ↔ d∈used es ∧ d∉used todo) ∧
      ∀ e∈todo,
        (faces q es).SameCycle (q e.1) e.2 ∧ after e.1 + before e.2=0 := by
  let p := beforeSurgery ext l r a b
  let q := ext*pairedRotation boxes
  have nd' : (used es).Nodup := by
    rw [used_append] at nd
    exact (List.nodup_append.mp nd).1
  have rot : twist p a b = ext*(nested boxes).formPerm := by
    rw [shape]
    exact exact_contract_rotation ext l r a b (shape ▸ ndShape)
  have tr := nested_trace boxes ext ndShape fix non
  rw [←rot] at tr
  have zc := contract_zero p es a b ab sep nd z
  have zs : gap q es=0 := trace_zero tr es nd' zc
  have ints (e : D×D) (em : e∈todo) : AliveInterval q es e.1 e.2 := by
    obtain ⟨B,bm,s,h⟩ := localPair e em
    exact interval_of_packet ext boxes ndShape fix B bm es e.1 e.2 s h
  obtain ⟨final,hf,nf,zf,define⟩ := suppress_all q todo es nd' zs todoND live ints
  refine ⟨final,tr,hf,zf,nf,define,?_⟩
  intro e em
  exact ⟨interval_gap_same q es e.1 e.2 (ints e em),by rw [matched e em,add_neg_cancel]⟩

#print axioms exact_contract_rotation
#print axioms dipole_surgery
end AK3.SSeven.FreeCap.Dipole
