import LiteralApplication

namespace AK3.SSeven.FreeCap.LiteralMirror
open Equiv SewnCount Scaffold Surgery BandOverlay Seam CapSchedule Dipole Switch BandDeletion

private theorem core_last {D : Type} (a : D) (todo : List (D×D)) (non : todo≠[]) :
    ([(todo.getLast non).2,a],[(todo.getLast non).1])∈corePackets a todo := by
  induction todo with
  | nil => exact False.elim (non rfl)
  | cons e todo ih =>
    obtain ⟨q,p⟩ := e
    cases todo with
    | nil => simp [corePackets]
    | cons e es =>
      simpa [corePackets] using
        (List.mem_cons_of_mem ([p],[q]) (ih (by simp)))

private theorem second_to_third {D : Type} [DecidableEq D] (q b p : D) (xs : List D)
    (nd : (q::b::p::xs).Nodup) :
    (q::b::p::xs).formPerm b=p := by
  have e := List.formPerm_apply_getElem (q::b::p::xs) nd 1 (by simp)
  simp only [show 1+1=2 by rfl, Nat.mod_eq_of_lt (show 2<(q::b::p::xs).length by simp),
    List.getElem_cons_succ,List.getElem_cons_zero] at e
  exact e

theorem common_packet_steps {D : Type} [DecidableEq D] (ext : Perm D) (a b : D)
    (todo : List (D×D)) (non : todo≠[])
    (nd : (nested (mirrorPackets a b todo)).Nodup)
    (fix : ∀ d∈nested (mirrorPackets a b todo), ext d=d) :
    let q := ext*pairedRotation (mirrorPackets a b todo)
    q b=(todo.head non).2 ∧ q a=(todo.getLast non).1 := by
  cases todo with
  | nil => exact False.elim (non rfl)
  | cons e todo =>
    obtain ⟨x,y⟩ := e
    cases todo with
    | nil =>
      let B : List D×List D := ([y,a],[x,b])
      have hB : B∈mirrorPackets a b [(x,y)] := by simp [mirrorPackets,B]
      have ndB := box_nd nd B hB
      constructor
      · rw [packet_step ext _ nd fix B hB b (by simp [B,packet])]
        exact second_to_third x b y [a] ndB
      · rw [packet_step ext _ nd fix B hB a (by simp [B,packet])]
        exact List.formPerm_cons_concat_apply_last x a [b,y]
    | cons e es =>
      let H : List D×List D := ([y],[x,b])
      have hH : H∈mirrorPackets a b ((x,y)::e::es) := by simp [mirrorPackets,H]
      let z := (e::es).getLast (by simp)
      let T : List D×List D := ([z.2,a],[z.1])
      have hT : T∈mirrorPackets a b ((x,y)::e::es) :=
        List.mem_cons_of_mem _ (core_last a (e::es) (by simp))
      have ndH := box_nd nd H hH
      constructor
      · rw [packet_step ext _ nd fix H hH b (by simp [H,packet])]
        exact second_to_third x b y [] ndH
      · rw [packet_step ext _ nd fix T hT a (by simp [T,packet])]
        change (z.1 :: [z.2] ++ [a]).formPerm a=z.1
        exact List.formPerm_cons_concat_apply_last z.1 a [z.2]

private theorem cut_head_step {ds : List Cell} (f : FaceId ds) (u : Slot f)
    (n : leftTail f u≠[]) :
    duel ds (sideF f u)=(leftTail f u).head n := by
  rw [←clock_step f u,←clock_cut_form f u]
  have gen (l : List (Augmented ds)) (nz : l≠[]) :
      (l++[sideF f u]).formPerm (sideF f u)=l.head nz := by
    cases l with
    | nil => exact False.elim (nz rfl)
    | cons x xs => exact List.formPerm_cons_concat_apply_last x (sideF f u) xs
  exact gen _ n

/-- The first and last packets carry the two common-edge corners
across the boundary wrap. The common sides themselves are unpaired
at this stage, so the stated face step actually traverses the gap. -/
theorem actual_common_wrap {ds : List Cell} (f g : FaceId ds) (u : Slot f)
    (ne : f≠g) (opp : Anchored.rowWord g=FreeGroup.invRev (Anchored.rowWord f))
    (non : literalPairs f g u≠[]) (rest : BandList ds)
    (freeA : sideF f u∉used rest) (freeB : sideG f g u∉used rest) :
    let q := awayRotation f g * pairedRotation (mirrorPackets (sideF f u) (sideG f g u) (literalPairs f g u))
    faces q rest (sideG f g u)=duel ds (sideF f u) ∧
    faces q rest (sideF f u)=duel ds (sideG f g u) := by
  let a := sideF f u
  let b := sideG f g u
  let todo := literalPairs f g u
  let boxes := mirrorPackets a b todo
  let ext := awayRotation f g
  let q := ext*pairedRotation boxes
  have sh := mirror_shape a b todo non
  have cols := literal_columns f g u opp
  have shape : nested boxes=leftTail f u++[a]++rightTail f g u++[b] := by
    rw [sh,cols.1,cols.2]
  have nd := shape.symm ▸ literal_shape_nd f g u ne
  have fixed : ∀ d∈nested boxes, ext d=d := by
    intro d m
    rw [shape,List.append_assoc _ _ [b]] at m
    exact away_fixes ne d ((List.mem_append.mp m).imp (cut_in_clock f u)
      (cut_in_clock g (reverseSlot f g u)))
  obtain ⟨qb,qa⟩ := common_packet_steps ext a b todo non nd fixed
  have l : leftTail f u≠[] := by
    rw [←cols.1]
    simpa using non
  have r : rightTail f g u≠[] := by
    rw [←cols.2]
    simpa using non
  have f' := cut_head_step f u l
  have g' := cut_head_step g (reverseSlot f g u) r
  change faces q rest b=duel ds a ∧ faces q rest a=duel ds b
  constructor
  · change q (bandPerm rest b)=_
    rw [unused_band _ _ freeB,qb,f']
    have m := List.head_map (f := Prod.snd) (l := todo) (by simpa using non)
    have hh := congrArg List.head? cols.1
    rw [List.head?_eq_some_head (by simpa using non),List.head?_eq_some_head l] at hh
    exact m.symm.trans (Option.some.inj hh)
  · change q (bandPerm rest a)=_
    rw [unused_band _ _ freeA,qa,g']
    have m := List.getLast_map (f := Prod.fst) (l := todo) (by simpa using non)
    have h := List.head_reverse (l := todo.map Prod.fst) (by simpa using non)
    have hh := congrArg List.head? cols.2
    rw [List.head?_eq_some_head (by simpa using non),List.head?_eq_some_head r] at hh
    exact m.symm.trans (h.symm.trans (Option.some.inj hh))

#print axioms common_packet_steps
#print axioms actual_common_wrap
end AK3.SSeven.FreeCap.LiteralMirror
