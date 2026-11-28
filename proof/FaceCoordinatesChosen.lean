import KeptCounts

namespace AK3.SSeven.FreeCap.RawChart
open Equiv SewnCount Scaffold Surgery BandOverlay BandDeletion Seam CapSchedule ScaffoldBands SlotPrune Switch ComponentCensus
open LiveBoundary
open Curvature hiding tape
open scoped Classical
variable {ds : List Cell} {p : Perm (Augmented ds)}
  {es : BandList ds} {live : FaceId ds → Prop}

theorem relator_width_two (f : Sheet) : 2≤(relator f).length := by
  fin_cases f <;> decide +kernel

theorem rayStart_one (f : Sheet) (j : Nat) (h : j<(relator f).length) (b : Bool) :
    rayStart (f,j,b) 1 = if b then (j+1)%(relator f).length else j := by
  have n := relator_width_two f
  cases b
  · simp only [rayStart,faceSize,Bool.false_eq_true,ite_false,Nat.mod_eq_of_lt (show 1<(relator f).length by omega)]
    rw [show j+1+((relator f).length-1)=j+(relator f).length by omega]
    simp [Nat.mod_eq_of_lt h]
  · simp [rayStart,faceSize]

theorem ray_index_inj (f : Sheet) (a b : Nat) (ha : a<(relator f).length)
    (hb : b<(relator f).length) (s : Bool)
    (h : rayStart (f,a,s) 1=rayStart (f,b,s) 1) : a=b := by
  rw [rayStart_one f a ha,rayStart_one f b hb] at h
  cases s
  · exact h
  · have n := relator_width_two f
    simp only [ite_true] at h
    have shift (j : Nat) (hj : j<(relator f).length) :
        (j+1)%(relator f).length = if j+1=(relator f).length then 0 else j+1 := by
      split
      · simp_all
      · exact Nat.mod_eq_of_lt (by omega)
    rw [shift a ha,shift b hb] at h
    split at h <;> split at h <;> omega

theorem turn_pos_reached (f : Sheet) (a c : Nat)
    (ha : a<(relator f).length) (hc : c<(relator f).length) (s : Bool) :
    ∃ k, turnPos (f,a,s) k=c := by
  let n := (relator f).length
  change a<n at ha
  change c<n at hc
  cases s
  · by_cases le : c≤a
    · let k := a-c
      have hk : k<n := by dsimp [k]; omega
      refine ⟨k,?_⟩
      change (a+(n-k%n))%n=c
      rw [Nat.mod_eq_of_lt hk,show a+(n-k)=c+n by dsimp [k]; omega]
      simp [Nat.mod_eq_of_lt hc]
    · let k := a+n-c
      have hk : k<n := by dsimp [k]; omega
      refine ⟨k,?_⟩
      change (a+(n-k%n))%n=c
      rw [Nat.mod_eq_of_lt hk,show a+(n-k)=c by dsimp [k]; omega,Nat.mod_eq_of_lt hc]
  · by_cases le : a≤c
    · refine ⟨c-a,?_⟩
      change (a+(c-a))%n=c
      rw [show a+(c-a)=c by omega,Nat.mod_eq_of_lt hc]
    · refine ⟨n-a+c,?_⟩
      change (a+(n-a+c))%n=c
      rw [show a+(n-a+c)=c+n by omega]
      simp [Nat.mod_eq_of_lt hc]

theorem ray_index_reached (f : Sheet) (a : Nat) (ha : a<(relator f).length)
    (s : Bool) (j : Fin (relator f).length) :
    ∃ k, rayStart (advanceCorner (f,a,s) k) 1=j.val := by
  let n := (relator f).length
  have pos : 2≤n := relator_width_two f
  have hj : j.val<n := j.isLt
  cases s
  · obtain ⟨k,hk⟩ := turn_pos_reached f a j.val ha hj false
    refine ⟨k,?_⟩
    change rayStart (f,turnPos (f,a,false) k,false) 1=_
    rw [hk,rayStart_one f _ hj]
    rfl
  · let q := if j.val=0 then n-1 else j.val-1
    have qn : q<n := by dsimp [q]; split <;> omega
    obtain ⟨k,hk⟩ := turn_pos_reached f a q ha qn true
    refine ⟨k,?_⟩
    change rayStart (f,turnPos (f,a,true) k,true) 1=_
    rw [hk,rayStart_one f _ qn]
    change (q+1)%n=j.val
    by_cases z : j.val=0
    · have e : q+1=n := by simp [q,z]; omega
      simp [e,z]
    · have e : q+1=j.val := by simp [q,z]; omega
      rw [e,Nat.mod_eq_of_lt hj]

theorem chosen_along_chart (s : Live ds p es live) (k : Solid p es)
    (a : ChosenDart p es live k) (n : Nat) :
    chartRead (alongDarts (chosenDarts s k) a n).val.val=advanceCorner (chartRead a.val.val) n := by
  rw [chosen_along]
  exact along_reads s a.val n

theorem face_read_constant (s : Live ds p es live) (k : Solid p es)
    {a b : ChosenDart p es live k} (h : (chosenDarts s k).forward.SameCycle a b) :
    (chartRead a.val.val).1=(chartRead b.val.val).1 ∧
    (chartRead a.val.val).2.2=(chartRead b.val.val).2.2 ∧ a.val.val.1=b.val.val.1 := by
  obtain ⟨n,hn⟩ := (sameFace_along (chosenDarts s k) a b).mp h
  subst b
  rw [chosen_along_chart]
  refine ⟨rfl,rfl,?_⟩
  rw [chosen_along]
  exact (along_keeps_row s a.val n).symm

noncomputable def physicalFaceIndex (s : Live ds p es live) (k : Solid p es)
    (a : ChosenDart p es live k) :
    {b : ChosenDart p es live k // (chosenDarts s k).forward.SameCycle a b} ≃
    Fin (relator (chartRead a.val.val).1).length := by
  refine Equiv.ofBijective (fun b => ⟨rayStart (chartRead b.val.val.val) 1,?_⟩) ?_
  · rw [(face_read_constant s k b.property).1]
    exact Nat.mod_lt _ (face_pos _)
  · constructor
    · intro b c h
      have bb := face_read_constant s k b.property
      have cc := face_read_constant s k c.property
      have f := bb.1.symm.trans cc.1
      have sg := bb.2.1.symm.trans cc.2.1
      have hv : rayStart (chartRead b.val.val.val) 1=rayStart (chartRead c.val.val.val) 1 :=
        congrArg Fin.val h
      have r : chartRead b.val.val.val = chartRead c.val.val.val := by
        generalize eb : chartRead b.val.val.val = rb at f sg hv ⊢
        generalize ec : chartRead c.val.val.val = rc at f sg hv ⊢
        obtain ⟨bi,bj,bs⟩ := rb
        obtain ⟨ci,cj,cs⟩ := rc
        change bi=ci at f
        subst ci
        change bs=cs at sg
        subst cs
        have bp : bj<(relator bi).length := by
          have ok := (chart_data _ b.val.val.property.2).1
          simpa [eb,supportedCorner,faceSize] using ok
        have cp : cj<(relator bi).length := by
          have ok := (chart_data _ c.val.val.property.2).1
          simpa [ec,supportedCorner,faceSize] using ok
        have eq := ray_index_inj bi bj cj bp cp bs hv
        rw [eq]
      exact Subtype.ext (Subtype.ext (Subtype.ext
        (chart_read_inj_row b.val.val.property.2 c.val.val.property.2 (bb.2.2.symm.trans cc.2.2) r)))
    · intro j
      let c := chartRead a.val.val
      have ok := (chart_data _ a.val.property.2).1
      obtain ⟨n,hn⟩ := ray_index_reached c.1 c.2.1 ok c.2.2 j
      let b := alongDarts (chosenDarts s k) a n
      refine ⟨⟨b,(sameFace_along _ _ _).mpr ⟨n,rfl⟩⟩,Fin.ext ?_⟩
      change rayStart (chartRead b.val.val) 1=j.val
      rw [chosen_along_chart]
      exact hn

#print axioms ray_index_reached
#print axioms physicalFaceIndex
end AK3.SSeven.FreeCap.RawChart
