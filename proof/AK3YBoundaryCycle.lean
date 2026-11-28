import AK3YBoundaryPiece

namespace AK3.YBoundary
open AK3.Class31Orbit (fQuot fy)
open AK3.YSeam (Slot good)
open AK3.WeightedExit.BrittonSpelling (Segment eval cyclicOK)
noncomputable section

namespace Piece
def append (a b : Piece) : Piece :=
  ⟨b.last,a.inner.link a.gap b.inner,b.gap⟩

theorem append_good (a b : Piece) (ha : a.Good) (hb : b.Good) :
    (append a b).Good := ⟨Run.good_link _ _ _ ha.1 ha.2 hb.1,hb.2⟩

theorem append_eval (a b : Piece) : (append a b).value=a.value*b.value := by
  unfold value append
  simp only [Run.core_link]
  group

theorem append_size (a b : Piece) : (append a b).inner.size=a.inner.size+b.inner.size :=
  Run.size_link _ _ _
end Piece

def route (d : Relative) (cur : Slot) : List Slot → Slot → Piece
  | [], z => emit d cur z
  | b::t, z => (emit d cur b).append (route d b t z)

def changes (cur : Slot) : List Slot → Slot → ℕ
  | [], z => crossed cur z
  | b::t, z => crossed cur b+changes b t z

def slotRun (d : Relative) (s : List Slot) : fQuot := (s.map (slotValue d)).prod

theorem route_good (d : Relative) (hd : d.Good) (a z : Slot) (s : List Slot)
    (h : ((a::s)++[z]).IsChain good) : (route d a s z).Good := by
  induction s generalizing a with
  | nil => exact emit_good d hd a z (List.isChain_pair.mp h)
  | cons k t ih =>
    change (a::k::(t++[z])).IsChain good at h
    obtain ⟨first,rest⟩ := List.isChain_cons_cons.mp h
    exact Piece.append_good _ _ (emit_good _ hd _ _ first) (ih _ rest)

theorem route_length (d : Relative) (a z : Slot) (s : List Slot) :
    (route d a s z).inner.size=3*(s.length+1)+changes a s z*d.inner.size := by
  induction s generalizing a with
  | nil => exact emit_size _ _ _
  | cons b t ih =>
    simp only [route,Piece.append_size,emit_size,ih,changes,Nat.add_mul,List.length_cons]
    omega

theorem route_eval (d : Relative) (a z : Slot) (s : List Slot) :
    (route d a s z).value=suffix d a*slotRun d s*front d z := by
  induction s generalizing a with
  | nil => simpa [route,slotRun] using emit_eval d a z
  | cons b t ih =>
    rw [route,Piece.append_eval,emit_eval,ih]
    have e : slotRun d (b::t)=slotValue d b*slotRun d t := rfl
    rw [e,←slot_factor]
    group

/-- Exact chronological spelling, including the final wrap, for every
nonempty cyclically reduced label word. Each seed contributes 3 stable
letters, and each switch contributes one copy of the relative length. -/
theorem closed_exact (d : Relative) (hd : d.Good) (a : Slot) (s : List Slot)
    (h : ((a::s)++[a]).IsChain good) :
    ∃ t : List Segment, cyclicOK t=true ∧
      slotRun d (a::s)=front d a*eval t*(front d a)⁻¹ ∧
      t.length=3*(s.length+1)+changes a s a*d.inner.size := by
  let p := route d a s a
  have hg := route_good d hd a a s h
  refine ⟨p.inner.pack p.gap,Run.packed_cycle _ _ hg.1 hg.2,?_,?_⟩
  · have e : eval (p.inner.pack p.gap)=p.value := Run.pack_eval _ _
    have e2 : slotRun d (a::s)=slotValue d a*slotRun d s := rfl
    rw [e,e2]
    unfold p
    rw [route_eval,←slot_factor]
    group
  · rw [Run.pack_size]
    exact route_length d a a s

end
open Lean in
run_cmd do
  for d in [``route_good,``route_length,``route_eval,``closed_exact] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"

end AK3.YBoundary
