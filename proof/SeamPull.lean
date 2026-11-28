import SeamDual

namespace AK3.SSeven.FreeCap.Seam
open Equiv BandDeletion BandOverlay ScaffoldBands SewnCount CapSchedule
variable {D : Type} [Finite D] [DecidableEq D]

theorem flip_last_zero (rot : Perm D) (tr : List (D×D)) (a b : D) (ne : a≠b) :
    gap rot (tr++[(b,a)])=gap rot (tr++[(a,b)]) := by
  classical
  rw [gap_snoc _ _ _ _ (Ne.symm ne),gap_snoc _ _ _ _ ne]
  have c : (comp rot tr).r b a ↔ (comp rot tr).r a b :=
    ⟨(comp rot tr).symm,(comp rot tr).symm⟩
  have s : (faces rot tr).SameCycle b a ↔ (faces rot tr).SameCycle a b :=
    ⟨Perm.SameCycle.symm,Perm.SameCycle.symm⟩
  simp only [c,s]

structure Pull (rot : Perm D) (tr : List (D×D)) (a b : D)
    (rest : List (D×D)) : Prop where
  used_exact : (used tr).Perm (a::b::used rest)
  product_exact : bandPerm tr=bandPerm (rest++[(a,b)])
  gap_exact : gap rot tr=gap rot (rest++[(a,b)])

theorem pull_port (rot : Perm D) (tr : List (D×D)) (nd : (used tr).Nodup)
    (a : D) (ha : a∈used tr) : ∃ b rest, Pull rot tr a b rest := by
  obtain ⟨⟨x,y⟩,hm,e⟩ := used_mem.mp ha
  let tail := tr.erase (x,y)
  have perm : tr.Perm (tail++[(x,y)]) :=
    ((List.perm_cons_erase hm).trans (List.perm_append_comm (l₁ := [(x,y)]) (l₂ := tail)))
  have ud := used_perm perm
  have pe := band_perm_order perm nd
  have ge := gap_perm rot perm nd
  have usedp : (used tr).Perm (x::y::used tail) := by
    rw [used_append] at ud
    exact ud.trans (by simpa [used] using
      (List.perm_append_comm (l₁ := used tail) (l₂ := [x,y])))
  rcases e with rfl|rfl
  · exact ⟨y,tail,usedp,pe,ge⟩
  · have xy : x≠a := (List.nodup_cons.mp (usedp.nodup_iff.mp nd)).1 ∘
        (fun h => List.mem_cons.mpr (.inl h))
    refine ⟨x,tail,usedp.trans (List.Perm.swap a x _),?_,ge.trans
      (flip_last_zero rot tail x a xy).symm⟩
    rw [pe]
    simp [bandPerm,Equiv.swap_comm x a]

omit [Finite D] in
theorem pull_nodup {rot : Perm D} {tr rest : List (D×D)} {a b : D}
    (p : Pull rot tr a b rest) (nd : (used tr).Nodup) :
    (used (rest++[(a,b)])).Nodup := by
  rw [used_append]
  exact (List.perm_append_comm (l₁ := [a,b]) (l₂ := used rest)).nodup_iff.mp
    (p.used_exact.nodup_iff.mp nd)

theorem pull_zero {rot : Perm D} {tr rest : List (D×D)} {a b : D}
    (p : Pull rot tr a b rest) (nd : (used tr).Nodup) (z : gap rot tr=0) :
    gap rot rest=0 := by
  apply delete_last_zero rot rest a b (proper_of_used (pull_nodup p nd))
  rwa [←p.gap_exact]

#print axioms pull_port
#print axioms pull_zero
end AK3.SSeven.FreeCap.Seam
