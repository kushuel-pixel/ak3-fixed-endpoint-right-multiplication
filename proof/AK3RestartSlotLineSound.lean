import AK3RestartSlotChecker

namespace AK3.RestartSlots

def LineValid (f : Nat → Nat) (ls : Array Nat) : Prop :=
  ∀ i < 6, ∀ j < 6, lineId ls i = lineId ls j → f i = f j

def ContactHolds (f : Nat → Nat) (e : Nat × Nat) : Prop :=
  e.1 < 6 ∧ e.2 < 6 ∧ f e.1 = f e.2

private theorem line_map_apply {s : Array Nat} {i : Nat} (hi : i < s.size)
    (F : Nat → Nat) : lineId (s.map F) i = F (lineId s i) := by
  simp only [lineId,Array.getElem?_map,Array.getElem?_eq_getElem hi,Option.map_some,Option.getD_some]

private theorem lineSeed_sound (f : Nat → Nat) : LineValid f lineSeed := by
  intro i hi j hj he
  have hi' : ∀ t : Fin 6, lineId lineSeed t.val = t.val := by decide +kernel
  rw [hi' ⟨i,hi⟩,hi' ⟨j,hj⟩] at he
  exact congrArg f he

theorem lineMerge_sound (f : Nat → Nat) (s : Array Nat) (a b : Nat)
    (sz : s.size = 6) (hs : LineValid f s) (he : ContactHolds f (a,b)) :
    (lineMerge s a b).size = 6 ∧ LineValid f (lineMerge s a b) := by
  let x := lineId s a
  let y := lineId s b
  let g := fun t : Nat => if t = x then y else t
  change (if x = y then s else s.map g).size = 6 ∧ LineValid f (if x = y then s else s.map g)
  by_cases hxy : x = y
  · simpa only [hxy,ite_true] using And.intro sz hs
  · simp only [hxy,ite_false,Array.size_map]
    refine ⟨sz,?_⟩
    intro i hi j hj e
    have hi' : i < s.size := by simpa only [sz] using hi
    have hj' : j < s.size := by simpa only [sz] using hj
    rw [line_map_apply hi' g,line_map_apply hj' g] at e
    by_cases hx : lineId s i = x
    · by_cases hy : lineId s j = x
      · exact hs i hi j hj (hx.trans hy.symm)
      · have hjy : y = lineId s j := by simpa only [g,hx,hy,ite_true,ite_false] using e
        exact (hs i hi a he.1 hx).trans (he.2.2.trans (hs b he.2.1 j hj hjy))
    · by_cases hy : lineId s j = x
      · have hiy : lineId s i = y := by simpa only [g,hx,hy,ite_true,ite_false] using e
        exact (hs i hi b he.2.1 hiy).trans (he.2.2.symm.trans (hs a he.1 j hj hy.symm))
      · exact hs i hi j hj (by simpa only [g,hx,hy,ite_false] using e)

private theorem line_from_sound (f : Nat → Nat) (es : List (Nat × Nat)) (s : Array Nat)
    (sz : s.size = 6) (hs : LineValid f s) (he : ∀ e ∈ es, ContactHolds f e) :
    let t := es.foldl (fun u (a,b) => lineMerge u a b) s
    t.size = 6 ∧ LineValid f t := by
  induction es generalizing s with
  | nil => exact ⟨sz,hs⟩
  | cons e es ih =>
    obtain ⟨uz,uv⟩ := lineMerge_sound f s e.1 e.2 sz hs (he e List.mem_cons_self)
    exact ih _ uz uv (fun v hv => he v (List.mem_cons_of_mem _ hv))

theorem lineGroups_sound (f : Nat → Nat) (es : List (Nat × Nat))
    (he : ∀ e ∈ es, ContactHolds f e) :
    (lineGroups es).size = 6 ∧ LineValid f (lineGroups es) :=
  line_from_sound f es lineSeed rfl (lineSeed_sound f) he

open Lean in
run_cmd do
  for n in [``lineMerge_sound,``lineGroups_sound] do
    let used ← Lean.collectAxioms n
    unless used.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartSlots
