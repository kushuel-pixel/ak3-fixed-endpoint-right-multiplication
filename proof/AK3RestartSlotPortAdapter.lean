import AK3RestartSlotCapacitySound

namespace AK3.RestartSlots

/-- An abstract assignment genuinely distinguishes every actual slot on this side.
The line labels and the integer offsets are arbitrary. -/
def PortModel (m side : Nat) (edge : List Nat) (line : Nat → Nat) (f : Nat → Int) : Prop :=
  ∀ a < 8, ∀ b < 8, tag edge a = tag edge b ↔
    line (bandLine side a) = line (bandLine side b) ∧
      Int.ModEq (m : Int) (slotValue side f a) (slotValue side f b)

def TurnModel (line : Nat → Nat) (f3 f4 : Nat → Int) (i j h : Nat)
    (peak valley : Int) : Prop :=
  line (bandLine 1 i) = line (bandLine 0 j) ∧
  line (bandLine 1 j) = line (bandLine 1 h) ∧
  line (bandLine 0 h) = line (bandLine 0 i) ∧
  Int.ModEq 4 (slotValue 1 f4 h - slotValue 1 f4 j) peak ∧
  Int.ModEq 3 (slotValue 0 f3 i - slotValue 0 f3 h) valley

theorem bandLine_bound (side a : Nat) (ha : a < 8) : bandLine side a < 6 := by
  have checked : ∀ b : Fin 8, (band b.val).fromLine < 6 ∧ (band b.val).toLine < 6 := by
    decide +kernel
  have h := checked ⟨a,ha⟩
  unfold bandLine
  split
  · exact h.1
  · exact h.2

theorem representative_bound {edge : List Nat} {a : Nat} (h : a ∈ representativeBands edge) :
    a < 8 := List.mem_range.mp (List.mem_filter.mp h).1

private theorem distinct_tags {edge : List Nat} {a b : Nat}
    (ha : a ∈ representativeBands edge) (hb : b ∈ representativeBands edge) (hne : a ≠ b) :
    tag edge a ≠ tag edge b := by
  intro ee
  have impossible {x y : Nat} (hxy : x < y) (hy : y ∈ representativeBands edge)
      (e : tag edge x = tag edge y) : False := by
    have h := (List.mem_filter.mp hy).2
    have he : (List.range y).any (fun t => tag edge y == tag edge t) = true :=
      List.any_eq_true.mpr ⟨x,List.mem_range.mpr hxy,beq_iff_eq.mpr e.symm⟩
    simp [he] at h
  rcases lt_or_gt_of_ne hne with h | h
  · exact impossible h hb ee
  · exact impossible h ha ee.symm

private theorem repSep {m side : Nat} {edge : List Nat} {line : Nat → Nat} {f : Nat → Int}
    (hv : PortModel m side edge line f) :
    Separated m side (representativeBands edge) line f := by
  intro a ha b hb ne hl hm
  exact distinct_tags ha hb ne ((hv a (representative_bound ha) b (representative_bound hb)).mpr ⟨hl,hm⟩)

private theorem folded_info {edge : List Nat} {a b : Nat} (h : (a,b) ∈ foldedBands edge) :
    a < 8 ∧ b < 8 ∧ tag edge a = tag edge b := by
  obtain ⟨e,he,hu⟩ := List.mem_filterMap.mp h
  have be := List.mem_range.mp he
  cases hf : (List.range e).find? (fun r => tag edge e == tag edge r) with
  | none => simp [hf] at hu
  | some z =>
    have hz : (z,e) = (a,b) := by simpa only [hf,Option.map_some,Option.some.injEq] using hu
    cases hz
    exact ⟨lt_trans (List.mem_range.mp (List.mem_of_find?_eq_some hf)) be,be,
      (beq_iff_eq.mp (List.find?_some (p := fun r => tag edge b == tag edge r) hf)).symm⟩

private theorem mandatory_lines {edge : List Nat} {line : Nat → Nat} {f3 f4 : Nat → Int}
    (v3 : PortModel 3 0 edge line f3) (v4 : PortModel 4 1 edge line f4) :
    ∀ e ∈ sameBlockContacts (foldedBands edge), ContactHolds line e := by
  intro e he
  obtain ⟨⟨a,b⟩,hab,hm⟩ := List.mem_flatMap.mp he
  obtain ⟨ha,hb,hc⟩ := folded_info hab
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact ⟨bandLine_bound 0 a ha,bandLine_bound 0 b hb,((v3 a ha b hb).mp hc).1⟩
  · exact ⟨bandLine_bound 1 a ha,bandLine_bound 1 b hb,((v4 a ha b hb).mp hc).1⟩

private theorem residueLink_holds (m side a b : Nat) (f : Nat → Int) (d : Int)
    (hm : Int.ModEq (m : Int) (slotValue side f a - slotValue side f b) d) :
    OffsetHolds m f (residueLink side a b d) := by
  have v := (hm.sub_right (bandPhase side a)).add_right (bandPhase side b)
  unfold slotValue at v
  rw [show bandPhase side a + f (bandLine side a) - (bandPhase side b + f (bandLine side b))
       - bandPhase side a + bandPhase side b = f (bandLine side a) - f (bandLine side b) by omega] at v
  exact v

private theorem folded_offsets {m side : Nat} {edge : List Nat} {line : Nat → Nat} {f : Nat → Int}
    (hv : PortModel m side edge line f) :
    ∀ e ∈ foldedEquations side (foldedBands edge), InBounds e ∧ OffsetHolds m f e := by
  intro e he
  obtain ⟨⟨a,b⟩,hm,rfl⟩ := List.mem_map.mp he
  obtain ⟨ha,hb,ht⟩ := folded_info hm
  have hp := ((hv a ha b hb).mp ht).2
  have hz : Int.ModEq (m : Int) (slotValue side f a - slotValue side f b) 0 := by
    simpa only [sub_self] using hp.sub (Int.ModEq.refl (n := (m : Int)) (slotValue side f b))
  exact ⟨⟨bandLine_bound side a ha,bandLine_bound side b hb⟩,residueLink_holds m side a b f 0 hz⟩

theorem baseSlotPass_sound {edge : List Nat} {line : Nat → Nat} {f3 f4 : Nat → Int}
    (v3 : PortModel 3 0 edge line f3) (v4 : PortModel 4 1 edge line f4) :
    baseSlotPass edge = true := by
  let rs := representativeBands edge
  let bs := foldedBands edge
  let ls := lineGroups (sameBlockContacts bs)
  have hl : LineValid line ls := (lineGroups_sound line _ (mandatory_lines v3 v4)).2
  have hn : rs.Nodup := List.nodup_range.filter _
  have hc (side : Nat) : ∀ bandId ∈ rs, bandLine side bandId < 6 :=
    fun e he => bandLine_bound side e (representative_bound he)
  have h3 := slotPass_sound 3 0 (by decide) rs ls _ line f3 hn (hc 0) hl (repSep v3) (folded_offsets v3)
  have h4 := slotPass_sound 4 1 (by decide) rs ls _ line f4 hn (hc 1) hl (repSep v4) (folded_offsets v4)
  change (slotPass 3 0 rs ls (foldedEquations 0 bs) &&
    slotPass 4 1 rs ls (foldedEquations 1 bs)) = true
  rw [h3,h4]
  rfl

private theorem turn_lines {line : Nat → Nat} {f3 f4 : Nat → Int} {i j h : Nat} {p q : Int}
    (ha : i < 8) (hb : j < 8) (hh : h < 8) (ht : TurnModel line f3 f4 i j h p q) :
    ∀ e ∈ turnContacts i j h, ContactHolds line e := by
  intro e he
  simp only [turnContacts,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl
  · exact ⟨bandLine_bound 1 i ha,bandLine_bound 0 j hb,ht.1⟩
  · exact ⟨bandLine_bound 1 j hb,bandLine_bound 1 h hh,ht.2.1⟩
  · exact ⟨bandLine_bound 0 h hh,bandLine_bound 0 i ha,ht.2.2.1⟩

private theorem added_turn_offset {m side a b : Nat} {edge : List Nat} {line : Nat → Nat}
    {f : Nat → Int} {d : Int} (pv : PortModel m side edge line f)
    (ha : a < 8) (hb : b < 8)
    (ht : Int.ModEq (m : Int) (slotValue side f a - slotValue side f b) d) :
    ∀ e ∈ foldedEquations side (foldedBands edge) ++ [residueLink side a b d],
      InBounds e ∧ OffsetHolds m f e := by
  intro e he
  rcases List.mem_append.mp he with h | h
  · exact folded_offsets pv e h
  · have e' : e = residueLink side a b d := List.mem_singleton.mp h
    subst e
    exact ⟨⟨bandLine_bound side a ha,bandLine_bound side b hb⟩,residueLink_holds m side a b f d ht⟩

theorem turnSlotPass_sound {edge : List Nat} {line : Nat → Nat} {f3 f4 : Nat → Int}
    {i j h : Nat} {p q : Int}
    (v3 : PortModel 3 0 edge line f3) (v4 : PortModel 4 1 edge line f4)
    (hi : i < 8) (hj : j < 8) (hh : h < 8) (tv : TurnModel line f3 f4 i j h p q) :
    turnSlotPass (representativeBands edge) (foldedBands edge) i j h p q = true := by
  let rs := representativeBands edge
  let bs := foldedBands edge
  let es := sameBlockContacts bs ++ turnContacts i j h
  let ls := lineGroups es
  have lv : ∀ e ∈ es, ContactHolds line e := by
    intro e he
    exact (List.mem_append.mp he).elim (mandatory_lines v3 v4 e) (turn_lines hi hj hh tv e)
  have hv := (lineGroups_sound line es lv).2
  have hn : rs.Nodup := List.nodup_range.filter _
  have hc (side : Nat) : ∀ bandId ∈ rs, bandLine side bandId < 6 :=
    fun e he => bandLine_bound side e (representative_bound he)
  have h3 := slotPass_sound 3 0 (by decide) rs ls _ line f3 hn (hc 0) hv (repSep v3)
    (added_turn_offset v3 hi hh tv.2.2.2.2)
  have h4 := slotPass_sound 4 1 (by decide) rs ls _ line f4 hn (hc 1) hv (repSep v4)
    (added_turn_offset v4 hh hj tv.2.2.2.1)
  change (slotPass 3 0 rs ls (foldedEquations 0 bs ++ [residueLink 0 i h q]) &&
    slotPass 4 1 rs ls (foldedEquations 1 bs ++ [residueLink 1 h j p])) = true
  rw [h3,h4]
  rfl

open Lean in
run_cmd do
  for n in [``bandLine_bound,``representative_bound,``baseSlotPass_sound,``turnSlotPass_sound] do
    let used ← Lean.collectAxioms n
    unless used.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartSlots
