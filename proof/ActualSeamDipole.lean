import LiteralApplication

namespace AK3.SSeven.FreeCap.LiteralMirror
open Equiv SewnCount Scaffold Surgery BandOverlay Seam CapSchedule ScaffoldBands Dipole BandDeletion Switch SlotPrune

theorem literal_face_large (i : Sheet) (s : Bool) : 1<(faceWord i s).length := by
  fin_cases i <;> cases s <;> decide +kernel

theorem actual_tasks_nonempty {ds : List Cell} (f g : FaceId ds) (u : Slot f)
    (i : Sheet) (s : Bool) (hf : Anchored.rowWord f=faceWord i s)
    (hg : Anchored.rowWord g=faceWord i (!s)) : literalPairs f g u ≠ [] := by
  have opp : Anchored.rowWord g=FreeGroup.invRev (Anchored.rowWord f) := by rw [hg,hf,switch_face]
  have len : 1<(clock f).length := by rw [clock_length,←width,hf]; exact literal_face_large i s
  have h := (literal_columns f g u opp).1
  intro e
  rw [e] at h
  have z : (leftTail f u).length=0 := by rw [←h]; rfl
  have k : (leftTail f u).length=(clock f).length-1 := by simp [afterCut]
  omega

/-- An actual inverse pair of original inner relator rows sharing
their reflected side can be removed. The Euler conclusion uses the
resulting matched map after deleting both actual row supports. The
non-common literal corner masses are supplied by the verified seven
relator words, not by abstract annotations. -/
theorem actual_seam_dipole {ds : List Cell} {es : BandList ds}
    (pl : Stage ds [] es) (signedEs : Signed (exactLabel ds) es)
    (f g : FaceId ds) (ne : f≠g) (u : Slot f) (i : Sheet) (s : Bool)
    (hf : Anchored.rowWord f=faceWord i s) (hg : Anchored.rowWord g=faceWord i (!s))
    (shared : bandPerm es (sideF f u)=sideG f g u) :
    let todo := literalPairs f g u
    let boxes := mirrorPackets (sideF f u) (sideG f g u) todo
    let q := awayRotation f g * pairedRotation boxes
    ∃ (rest out : BandList ds) (nd : (used out).Nodup)
      (gone : ∀ d∈nested boxes, d∉used out),
      Pull (duel ds) es (sideF f u) (sideG f g u) rest ∧
      Suppression q todo rest out ∧
      Signed (exactLabel ds) out ∧
      (let p := prune q (· ∉ nested boxes)
       let a := outsideMate nd gone
       deficit (Nat.card (Orbits p)) out.length
         (Nat.card (Orbits (p*a))) (Nat.card (Mix p a))=0) ∧
      ∀ e∈todo, (faces q rest).SameCycle (q e.1) e.2 ∧
        afterCoeff ds e.1 + beforeCoeff ds e.2=0 := by
  have opp : Anchored.rowWord g=FreeGroup.invRev (Anchored.rowWord f) := by rw [hg,hf,switch_face]
  let a := sideF f u
  let b := sideG f g u
  let todo := literalPairs f g u
  let ext := awayRotation f g
  have se : a≠b := fun e => ne (congrArg Sigma.fst (Sum.inr.inj e))
  obtain ⟨x,rest,hx⟩ := pull_port (duel ds) es pl.matching a (pl.inner_live ⟨f,u⟩)
  have mate := (Dipole.pull_mate hx pl.matching).1
  have xb : x = b := mate.symm.trans shared
  have h : Pull (duel ds) es a b rest := xb ▸ hx
  have cols := literal_columns f g u opp
  have ndShape : (todo.map Prod.snd++[a]++(todo.map Prod.fst).reverse++[b]).Nodup := by
    rw [cols.1,cols.2]
    exact literal_shape_nd f g u ne
  have fixed : ∀ d∈todo.map Prod.snd++[a]++(todo.map Prod.fst).reverse++[b], ext d=d := by
    intro d m
    rw [cols.1,cols.2,List.append_assoc _ _ [b]] at m
    apply away_fixes ne
    exact (List.mem_append.mp m).imp (cut_in_clock f u) (cut_in_clock g (reverseSlot f g u))
  have planrot : beforeSurgery ext (todo.map Prod.snd) (todo.map Prod.fst).reverse a b = duel ds := by
    rw [cols.1,cols.2]
    exact surgical_rotation_eq f g u (reverseSlot f g u)
  have hp := pull_nodup h pl.matching
  have z : gap (beforeSurgery ext (todo.map Prod.snd) (todo.map Prod.fst).reverse a b) (rest++[(a,b)])=0 := by
    rw [planrot,←h.gap_exact]
    exact pl.planar
  have live (d : Augmented ds) (m : d∈used todo) : d∈used rest := by
    obtain ⟨da,db,j,rfl⟩ := literal_not_common f g u ne opp d m
    have u := h.used_exact.mem_iff.mp (pl.inner_live j)
    rcases List.mem_cons.mp u with c|u
    · exact False.elim (da c)
    · rcases List.mem_cons.mp u with c|t
      · exact False.elim (db c)
      · exact t
  have sep : ¬ (beforeSurgery ext (todo.map Prod.snd) (todo.map Prod.fst).reverse a b).SameCycle a b := by
    rw [planrot]
    exact distinct_actual_cycles ne _ _
  obtain ⟨out,no,dead,steps,_,euler,angles⟩ := remove_reversed_faces ext a b rest todo
    (actual_tasks_nonempty f g u i s hf hg) ndShape fixed se sep hp z
    (literal_tasks_nd f g u ne opp) live _ _ (literal_tasks_corners f g u i s hf hg)
  have signRest := (pull_sign h pl.matching signedEs).2
  have signOut := suppression_signed (exactLabel ds) steps
    (List.nodup_append.mp (used_append rest [(a,b)] ▸ hp)).1 signRest (literal_pairs_signed f g u opp)
  exact ⟨rest,out,no,dead,h,steps,signOut,euler,angles⟩

#print axioms actual_seam_dipole
end AK3.SSeven.FreeCap.LiteralMirror
