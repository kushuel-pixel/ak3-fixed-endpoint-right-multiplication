import AK3RestartSlotChecker
import Mathlib.Data.Int.ModEq

namespace AK3.RestartSlots

def OffsetHolds (m : Nat) (f : Nat → Int) (e : OffsetEq) : Prop :=
  Int.ModEq (m : Int) (f e.a - f e.b) e.delta

def PotentialValid (m : Nat) (f : Nat → Int) (s : Array (Nat × Int)) : Prop :=
  ∀ i < 6, Int.ModEq (m : Int) (f i) (f (potential s i).1 + (potential s i).2)

def InBounds (e : OffsetEq) : Prop := e.a < 6 ∧ e.b < 6

private theorem map_potential {s : Array (Nat × Int)} {i : Nat} (hi : i < s.size)
    (F : Nat × Int → Nat × Int) :
    potential (s.map F) i = F (potential s i) := by
  simp only [potential,Array.getElem?_map,Array.getElem?_eq_getElem hi,Option.map_some,Option.getD_some]

private theorem seed_potential (m : Nat) (f : Nat → Int) : PotentialValid m f offsetSeed := by
  intro i hi
  have hfin : ∀ j : Fin 6, potential offsetSeed j.val = (j.val,0) := by decide +kernel
  have e := hfin ⟨i,hi⟩
  rw [e]
  simpa only [add_zero] using (Int.ModEq.refl (n := (m : Int)) (f i))

theorem offsetMerge_sound (m : Nat) (f : Nat → Int) (s : Array (Nat × Int)) (e : OffsetEq)
    (sz : s.size = 6) (hv : PotentialValid m f s) (hb : InBounds e) (he : OffsetHolds m f e) :
    ∃ t, offsetMerge m s e = some t ∧ t.size = 6 ∧ PotentialValid m f t := by
  let ra := (potential s e.a).1
  let rb := (potential s e.b).1
  let da := (potential s e.a).2
  let db := (potential s e.b).2
  let ex := (e.delta - da + db) % (m : Int)
  let F : Nat × Int → Nat × Int := fun (r,d) =>
    if r = ra then (rb,(d + ex) % (m : Int)) else (r,d)
  have a : Int.ModEq (m : Int) (f e.a) (f ra + da) := hv _ hb.1
  have b : Int.ModEq (m : Int) (f e.b) (f rb + db) := hv _ hb.2
  have e₁ : Int.ModEq (m : Int) (f ra + da - (f rb + db)) e.delta := (a.sub b).symm.trans he
  have e₂ := (e₁.sub_right da).add_right db
  rw [show f ra + da - (f rb + db) - da + db = f ra - f rb by omega] at e₂
  have d : Int.ModEq (m : Int) (f ra - f rb) ex := e₂.trans (Int.mod_modEq _ _).symm
  by_cases same : ra = rb
  · have dz : Int.ModEq (m : Int) ex 0 := by simpa only [same,sub_self] using d.symm
    have ex0 : ex = 0 := by
      change ex % (m : Int) = 0 % (m : Int) at dz
      simpa only [ex,Int.emod_emod,Int.zero_emod] using dz
    refine ⟨s,?_,sz,hv⟩
    change (if ra = rb then (if ex = 0 then some s else none) else some (s.map F)) = _
    simp only [same,ex0,ite_true]
  · refine ⟨s.map F,?_,by simpa only [Array.size_map] using sz,?_⟩
    · change (if ra = rb then (if ex = 0 then some s else none) else some (s.map F)) = _
      simp only [same,ite_false]
    · intro i hi
      have hsi : i < s.size := by simpa only [sz] using hi
      rw [map_potential hsi F]
      have old := hv i hi
      by_cases hr : (potential s i).1 = ra
      · rw [hr] at old
        have hd := d.add_right (f rb)
        rw [show f ra - f rb + f rb = f ra by omega] at hd
        have hshift : Int.ModEq (m : Int) (f ra + (potential s i).2)
            (f rb + (((potential s i).2 + ex) % (m : Int))) := by
          have htmp := hd.add_right (potential s i).2
          rw [show ex + f rb + (potential s i).2 = f rb + ((potential s i).2 + ex) by omega] at htmp
          exact htmp.trans ((Int.mod_modEq _ _).symm.add_left (f rb))
        simpa only [F,hr,ite_true] using old.trans hshift
      · simpa only [F,hr,ite_false] using old

private theorem solve_from_sound (m : Nat) (f : Nat → Int) (es : List OffsetEq)
    (hs : ∀ e ∈ es, InBounds e ∧ OffsetHolds m f e)
    (s : Array (Nat × Int)) (sz : s.size = 6) (hv : PotentialValid m f s) :
    ∃ t, es.foldl (fun st e => st.bind (fun a => offsetMerge m a e)) (some s) = some t ∧
      t.size = 6 ∧ PotentialValid m f t := by
  induction es generalizing s with
  | nil => exact ⟨s,rfl,sz,hv⟩
  | cons e es ih =>
    obtain ⟨hb,he⟩ := hs e List.mem_cons_self
    obtain ⟨u,hu,usz,uv⟩ := offsetMerge_sound m f s e sz hv hb he
    obtain ⟨t,ht,tsz,tv⟩ := ih (fun v h => hs v (List.mem_cons_of_mem _ h)) u usz uv
    have hu' : (some s).bind (fun a => offsetMerge m a e) = some u := hu
    exact ⟨t,by simpa only [List.foldl_cons,hu'] using ht,tsz,tv⟩

theorem solveOffsets_sound (m : Nat) (f : Nat → Int) (es : List OffsetEq)
    (hs : ∀ e ∈ es, InBounds e ∧ OffsetHolds m f e) :
    ∃ t, solveOffsets m es = some t ∧ t.size = 6 ∧ PotentialValid m f t :=
  solve_from_sound m f es hs offsetSeed rfl (seed_potential m f)

open Lean in
run_cmd do
  for n in [``offsetMerge_sound,``solveOffsets_sound] do
    let used ← Lean.collectAxioms n
    unless used.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartSlots
