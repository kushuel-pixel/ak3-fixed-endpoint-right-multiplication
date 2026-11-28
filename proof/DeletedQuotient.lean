import CoeffBands

namespace AK3.SSeven.FreeCap.CoeffErasure
open Equiv BandOverlay BandDeletion CapSchedule Surgery ScaffoldBands SlotPrune FaceRegions ComponentCensus
variable {D : Type} [DecidableEq D]

theorem component_twist (p : Perm D) (del : List (D×D)) (sq : bandPerm del*bandPerm del=1) :
    comp (p*bandPerm del) del=comp p del := by
  have one (q : Perm D) (x : D) : cls q del x=cls q del ((q*bandPerm del) x) :=
    (cls_product q del del (fun _ h => h) x).symm.trans (cls_rot q del _)
  have toL {x y : D} (h : link (p*bandPerm del) del x y) :
      cls p del x=cls p del y := by
    rcases h with rfl|h
    · exact one p x
    · exact cls_band p del h
  have toR {x y : D} (h : link p del x y) :
      cls (p*bandPerm del) del x=cls (p*bandPerm del) del y := by
    rcases h with rfl|h
    · have e : (p*bandPerm del)*bandPerm del=p := by rw [mul_assoc,sq,mul_one]
      simpa only [e] using one (p*bandPerm del) x
    · exact cls_band _ del h
  have eq : (comp (p*bandPerm del) del).r = (comp p del).r := by
    funext a b
    apply propext
    exact ⟨fun h => Quotient.exact (closure_respects (r:=link (p*bandPerm del) del)
      (f:=cls p del) (fun h => toL h) h),
      fun h => Quotient.exact (closure_respects (r:=link p del)
        (f:=cls (p*bandPerm del) del) (fun h => toR h) h)⟩
  have ext (a b : Setoid D) (h : a.r=b.r) : a=b := by
    obtain ⟨ar,ha⟩ := a
    obtain ⟨br,hb⟩ := b
    change ar=br at h
    subst br
    rfl
  exact ext _ _ eq

theorem band_append (a b : List (D×D)) :
    bandPerm (a++b)=bandPerm a * bandPerm b := by simp [bandPerm]

noncomputable def deleted (ds : List Cell) (tr : List (BPair ds)) :
    List (Augmented ds × Augmented ds) :=
  baseBands ds ++ bandPorts (dropCoeff ds tr)

noncomputable def keptFaces (ds : List Cell) (tr : List (BPair ds)) : Perm (Augmented ds) :=
  faces (verticesRotation ds) (bandPorts (keepStable ds tr))

omit [DecidableEq D] in
theorem perm_filters (test : D → Bool) (l : List D) :
    l.Perm ((l.filter (fun x => !test x)) ++ l.filter test) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases e : test a
    · simpa [List.filter_cons,e] using ih.cons a
    · have h := (ih.cons a).trans (List.perm_middle
        (a:=a) (l₁:=l.filter (fun x => !test x)) (l₂:=l.filter test)).symm
      simpa [List.filter_cons,e] using h

theorem bandPorts_append {ds : List Cell} (a b : List (BPair ds)) :
    (bandPorts (a++b) : List (Augmented ds×Augmented ds)) = bandPorts a ++ bandPorts b := by
  simp [bandPorts]

theorem used_deleted_nodup (ds : List Cell) {tr : List (BPair ds)}
    (all : (used tr).Perm (perimeter ds)) :
    (used (deleted ds tr)).Nodup := by
  have le : (deleted ds tr).Sublist (baseBands ds ++ bandPorts tr) :=
    ((List.filter_sublist).map _).append_left _
  exact (le.flatMap (fun e => [e.1,e.2])).nodup (augmented_distinct ds all)

theorem total_faces (ds : List Cell) (tr : List (BPair ds))
    (all : (used tr).Perm (perimeter ds)) :
    fullFaces ds tr = faces (verticesRotation ds) (baseBands ds ++ bandPorts tr) := by
  unfold fullFaces faces
  rw [band_append,base_band_perm,exact_retained_mates ds all]
  unfold edgeAfter
  rw [aug_prod,mul_one]
  simp [bandPerm]

theorem exact_global_regions (ds : List Cell) {tr : List (BPair ds)}
    (all : (used tr).Perm (perimeter ds)) :
    comp (fullFaces ds tr) (deleted ds tr) = comp (keptFaces ds tr) (deleted ds tr) := by
  have pp := (perm_filters (fun e : BPair ds => coeff (readOuter ds e.1)) tr).map
    (fun (a,b) => (port a,port b) : BPair ds → Augmented ds×Augmented ds)
  change (bandPorts tr : List (Augmented ds×Augmented ds)).Perm
    (bandPorts (keepStable ds tr ++ dropCoeff ds tr)) at pp
  rw [bandPorts_append] at pp
  have m := pp.append_left (baseBands ds)
  have t := (Scaffold.perm_swap (baseBands ds)
    (bandPorts (keepStable ds tr)) (bandPorts (dropCoeff ds tr)))
  have p : (baseBands ds ++ bandPorts tr).Perm
      (bandPorts (keepStable ds tr) ++ deleted ds tr) := by
    exact m.trans (by simpa only [deleted,List.append_assoc] using t)
  have inv : bandPerm (deleted ds tr)*bandPerm (deleted ds tr)=1 := by
    apply Equiv.ext
    exact band_invol _ (used_deleted_nodup ds all)
  rw [total_faces ds tr all,faces,band_perm_order p (augmented_distinct ds all),band_append,
    ←mul_assoc]
  exact component_twist (keptFaces ds tr) (deleted ds tr) inv

#print axioms component_twist
#print axioms exact_global_regions
end AK3.SSeven.FreeCap.CoeffErasure
