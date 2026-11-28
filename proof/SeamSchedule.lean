import SeamAlternating

namespace AK3.SSeven.FreeCap.Seam
open Equiv BandOverlay BandDeletion CapSchedule SewnCount ScaffoldBands Surgery Vertex
open Scaffold

abbrev BandList (ds : List Cell) := List (Augmented ds × Augmented ds)
abbrev duel (ds : List Cell) := overlay (perimeter ds).formPerm (faceForward ds)

structure Stage (ds : List Cell) (live : List (Boundary ds)) (es : BandList ds) : Prop where
  order : live.Sublist (perimeter ds)
  matching : (used es).Nodup
  planar : gap (duel ds) es=0
  original_live : ∀ i, original i∈used es ↔ i∈live
  extra_free : ∀ i, port i∉used es
  inner_live : ∀ i : Place ds, Sum.inr i∈used es

theorem stage_initial (ds : List Cell) : Stage ds (perimeter ds) (baseBands ds) := by
  refine ⟨List.Sublist.refl _,base_unique ds,actual_dual_base_zero ds,?_,?_,?_⟩
  · intro i
    constructor
    · intro _; simp [perimeter]
    · intro _
      exact (base_used_exact ds _).mpr ⟨(attachEquiv ds) (.inl i),by
        simp [oldToNew,addPorts]⟩
  · intro i h
    obtain ⟨d,e⟩ := (base_used_exact ds _).mp h
    unfold oldToNew at e
    generalize (attachEquiv ds).symm d = k at e
    cases k <;> simp [addPorts,port,original] at e
  · intro i
    exact (base_used_exact ds _).mpr ⟨(attachEquiv ds) (.inr i),by simp [oldToNew,addPorts]⟩

inductive Schedule (ds : List Cell) :
    List (Boundary ds) → BandList ds → BandList ds → Prop
  | done {es} : Stage ds [] es → Schedule ds [] es es
  | step {a b : Boundary ds} {pre tail old next finish} :
      inverse (readOuter ds a) (readOuter ds b) →
      Spliced (duel ds) (original a) (original b) old next →
      Stage ds (pre++tail) next → Schedule ds (pre++tail) next finish →
      Schedule ds (pre++a::b::tail) old finish

theorem stage_splice {ds : List Cell} (pre tail : List (Boundary ds)) (a b : Boundary ds)
    {old : BandList ds} (h : Stage ds (pre++a::b::tail) old) :
    ∃ next, Spliced (duel ds) (original a) (original b) old next ∧ Stage ds (pre++tail) next := by
  have liveND := h.order.nodup (List.nodup_finRange _)
  have suffix := (List.nodup_append.mp liveND).2.1
  have ab : a≠b := fun e => (List.nodup_cons.mp suffix).1 (List.mem_cons.mpr (.inl e))
  have aa : original a∈used old := (h.original_live a).mpr (by simp)
  have bb : original b∈used old := (h.original_live b).mpr (by simp)
  obtain ⟨n,pos,e,g⟩ := lift_cancel_interval (List.nodup_finRange _) (faceForward ds)
    pre tail a b h.order old h.original_live h.extra_free
  obtain ⟨new,nd,z,step,mem⟩ := splice (duel ds) old h.matching h.planar
    (original a) (original b) (by simpa [original] using ab) aa bb n pos e g
  have sub : (pre++tail).Sublist (pre++a::b::tail) :=
    ((List.Sublist.refl tail).cons b |>.cons a).append_left pre
  refine ⟨new,step,sub.trans h.order,nd,z,?_,?_,?_⟩
  · intro i
    rw [mem,h.original_live]
    have notpreA : a∉pre := fun hp =>
      (List.nodup_append.mp liveND).2.2 _ hp _ (by simp) rfl
    have notpreB : b∉pre := fun hp =>
      (List.nodup_append.mp liveND).2.2 _ hp _ (by simp) rfl
    have nottailA : a∉tail := fun hp => (List.nodup_cons.mp suffix).1 (List.mem_cons_of_mem _ hp)
    have nottailB : b∉tail := (List.nodup_cons.mp (List.nodup_cons.mp suffix).2).1
    constructor
    · rintro ⟨u,ua,ub⟩
      have ia : i≠a := fun e => ua (congrArg original e)
      have ib : i≠b := fun e => ub (congrArg original e)
      simpa [ia,ib] using u
    · intro u
      refine ⟨sub.subset u,?_,?_⟩
      · intro e
        have ia : i=a := by simpa [original] using e
        subst i
        simp [notpreA,nottailA] at u
      · intro e
        have ib : i=b := by simpa [original] using e
        subst i
        simp [notpreB,nottailB] at u
  · intro i m
    exact h.extra_free i ((mem _).mp m).1
  · intro i
    exact (mem _).mpr ⟨h.inner_live i,by simp [original],by simp [original]⟩

/-- The full exact free cancellation, in its original chronological
order, preserves the Euler deficit on the relator-face side. -/
theorem run_exact {ds : List Cell} {w : Word} (r : FreeGroup.Red w []) :
    ∀ live es, Stage ds live es → live.map (readOuter ds)=w →
      ∃ final, Schedule ds live es final ∧ Stage ds [] final := by
  induction r using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro live es h e
    have a := List.map_eq_nil_iff.mp e
    subst live
    exact ⟨es,.done h,h⟩
  | head raw _ ih =>
    intro live es h eq
    generalize ee : live.map (readOuter ds) = w at raw
    rw [eq] at ee
    subst w
    cases raw with
    | @not pre tail x sign =>
      obtain ⟨l,q,ql,lp,qp⟩ := List.map_eq_append_iff.mp eq
      cases q with
      | nil => simp at qp
      | cons a q =>
        cases q with
        | nil => simp at qp
        | cons b t =>
          have ends : readOuter ds a=(x,sign) ∧ readOuter ds b=(x,!sign) ∧
              t.map (readOuter ds)=tail :=
            by simpa only [List.map_cons,List.cons.injEq] using qp
          subst live
          obtain ⟨next,act,ns⟩ := stage_splice l t a b h
          have lit : (l++t).map (readOuter ds)=pre++tail := by simp [lp,ends.2.2]
          obtain ⟨out,hist,last⟩ := ih _ _ ns lit
          exact ⟨out,.step (by simp [inverse,ends.1,ends.2.1]) act ns hist,last⟩

theorem exact_seam_planar (hy : yQ=1) :
    ∃ (ds : List Cell) (es : BandList ds),
      Schedule ds (perimeter ds) (baseBands ds) es ∧ Stage ds [] es := by
  obtain ⟨ds,h⟩ := collapse_cap hy
  have lit : FreeGroup.Red ((perimeter ds).map (readOuter ds)) [] := by
    rw [perimeter_labels]; exact add_exception_letter h
  obtain ⟨es,tr,last⟩ := run_exact lit _ _ (stage_initial ds) rfl
  exact ⟨ds,es,tr,last⟩

#print axioms stage_splice
#print axioms exact_seam_planar
end AK3.SSeven.FreeCap.Seam
