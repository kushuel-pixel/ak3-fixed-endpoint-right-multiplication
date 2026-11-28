import LiveRegionBalance

namespace AK3.SSeven.FreeCap.LiveBoundary
open Equiv BandOverlay BandDeletion CapSchedule SewnCount ScaffoldBands Seam ComponentCensus Surgery
open Anchored (stable exceptionRow)
open SeamBoundary (retained erased full gl gr stableBand)
open scoped Classical BigOperators

variable {ds : List Cell} {p : Perm (Augmented ds)} {es : BandList ds} {live : FaceId ds → Prop}

abbrev Solid (p : Perm (Augmented ds)) (es : BandList ds) := Components p (retained ds es)
abbrev Rim (p : Perm (Augmented ds)) (es : BandList ds) := Orbits (faces p (retained ds es))
abbrev rimAt (p : Perm (Augmented ds)) (es : BandList ds) (i : Place ds) : Rim p es :=
  Quotient.mk _ (.inr i)

noncomputable def rimWeight (p : Perm (Augmented ds)) (es : BandList ds)
    (live : FaceId ds → Prop) (b : Rim p es) : ZMod 5 :=
  ∑ i : Place ds, if rimAt p es i=b then liveUnit live i else 0

theorem rim_balance (s : Live ds p es live) [Fintype (Rim p es)] (r : region p es) :
    (∑ b : Rim p es, if gr p (retained ds es) (erased ds es) (split_nd s) b=r
      then rimWeight p es live b else 0) =
      if r=tag p es (start (exceptionRow ds)) then (-1 : ZMod 5) else 0 := by
  have eq : (∑ b : Rim p es, if gr p (retained ds es) (erased ds es) (split_nd s) b=r
      then rimWeight p es live b else 0) =
      ∑ i : Place ds, if tag p es i=r then liveUnit live i else 0 := by
    unfold rimWeight
    simp only [Finset.ite_sum_zero]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single (rimAt p es i)]
    · change (if tag p es i=r then (if rimAt p es i=rimAt p es i then liveUnit live i else 0) else 0) = _
      simp
    · intro b _ ne
      simp [ne.symm]
    · simp
  exact eq.trans (live_region_balance s r)

theorem coeff_not_retained (s : Live ds p es live) (i : Place ds) (non : ¬ stable i) :
    (Sum.inr i : Augmented ds) ∉ used (retained ds es) := by
  intro mem
  obtain ⟨⟨a,b⟩,hd,alt⟩ := used_mem.mp mem
  have both : (a,b)∈es ∧ stableBand ds (a,b)=true := List.mem_filter.mp hd
  have lab : (exactLabel ds a).1=1 := of_decide_eq_true both.2
  have rb : exactLabel ds b=reflected (exactLabel ds a) := by
    have h := s.signed a (used_mem.mpr ⟨(a,b),both.1,.inl rfl⟩)
    rwa [(partners es s.matching a b both.1).1] at h
  apply non
  change (exactLabel ds (.inr i)).1=1
  rcases alt with alt|alt
  · change (Sum.inr i : Augmented ds)=a at alt
    rwa [alt]
  · change (Sum.inr i : Augmented ds)=b at alt
    rwa [alt,rb]

theorem rim_along (s : Live ds p es live) (i : Place ds) (li : live i.1)
    (n : Nat) (ordinary : ∀ k<n, ¬stable ((faceForward ds ^ k) i)) :
    rimAt p es i=rimAt p es ((faceForward ds ^ n) i) := by
  have step : (faces p (retained ds es) ^ n) (.inr i) =
    .inr ((faceForward ds ^ n) i) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ',pow_succ',Perm.mul_apply,Perm.mul_apply,ih (fun k hk => ordinary k (by omega))]
      have u := coeff_not_retained s _ (ordinary n (by omega))
      change p (bandPerm (retained ds es) (.inr ((faceForward ds ^ n) i))) =
        .inr (faceForward ds ((faceForward ds ^ n) i))
      rw [unused_band _ _ u,s.step _ (power_row i n ▸ li)]
  exact Quotient.sound (show (faces p (retained ds es)).SameCycle
    (.inr i) (.inr ((faceForward ds ^ n) i)) from ⟨n,by rw [zpow_natCast]; exact step⟩)

theorem rim_has_stable (s : Live ds p es live) (b : Rim p es) (nz : rimWeight p es live b≠0) :
    ∃ i : Place ds, live i.1 ∧ stable i ∧ rimAt p es i=b := by
  have hit : ∃ i : Place ds, rimAt p es i=b ∧ live i.1 ∧ ¬stable i ∧ rowHasStable i.1 := by
    by_contra! no
    apply nz
    apply Finset.sum_eq_zero
    intro i _
    by_cases e : rimAt p es i=b
    · by_cases li : live i.1
      · by_cases ni : ¬stable i
        · simp [e,li,ni,liveUnit,SeamBoundary.literalUnit,no i e li ni]
        · simp [e,li,ni,liveUnit,SeamBoundary.literalUnit]
      · simp [e,li,liveUnit]
    · simp [e]
  obtain ⟨i,eq,li,_,q,st⟩ := hit
  have ex : ∃ n : Nat, stable ((faceForward ds ^ n) i) := by
    obtain ⟨m,_,hm⟩ := ((same_face i (⟨i.1,q⟩ : Place ds)).mpr rfl).exists_pow_eq'
    exact ⟨m,hm.symm ▸ st⟩
  have ord (k : Nat) (hk : k < Nat.find ex) : ¬stable ((faceForward ds ^ k) i) :=
    fun v => (Nat.not_le_of_lt hk) (Nat.find_min' ex v)
  exact ⟨(faceForward ds ^ Nat.find ex) i,power_row i _ ▸ li,Nat.find_spec ex,
    (rim_along s i li _ ord).symm.trans eq⟩

theorem select_live (s : Live ds p es live) :
    ∃ (k : Solid p es) (b : Rim p es), fTag p (retained ds es) b=k ∧ rimWeight p es live b≠0 ∧
      (∀ j : Rim p es, fTag p (retained ds es) j=k → j≠b → rimWeight p es live j=0) ∧
      pieceGap p (retained ds es) k=0 ∧
      ∃ i : Place ds, live i.1 ∧ stable i ∧ rimAt p es i=b := by
  let _ := Fintype.ofFinite (Rim p es)
  have t := SeamBoundary.partition_forest p (retained ds es) (erased ds es)
    (split_nd s) (split_zero s)
  change (Incidence.incidenceGraph (fTag p (retained ds es))
    (gr p (retained ds es) (erased ds es) (split_nd s))).IsAcyclic at t
  obtain ⟨k,b,h,nz,other⟩ := Incidence.extract_component _ _ (rimWeight p es live) t
    (tag p es (start (exceptionRow ds))) (-1 : ZMod 5) (by decide) (rim_balance s)
  have e := split_nd s
  rw [show full ds es=retained ds es ++ erased ds es by rfl, used_append] at e
  have del : gap p (retained ds es)=0 :=
    erase_zero _ (List.sublist_append_left _ (erased ds es)) (split_nd s) (split_zero s)
  exact ⟨k,b,h,nz,other,all_pieces_zero p (retained ds es) (List.nodup_append.mp e).1 del k,
    rim_has_stable s b nz⟩

#print axioms select_live
end AK3.SSeven.FreeCap.LiveBoundary
