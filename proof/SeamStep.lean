import SeamMatching
import SeamOrder

namespace AK3.SSeven.FreeCap.Seam
open Equiv BandDeletion BandOverlay ScaffoldBands SewnCount CapSchedule Anchored
variable {D : Type} [Finite D] [DecidableEq D]

inductive Spliced (rot : Perm D) (a b : D) (old : List (D×D)) :
    List (D×D) → Prop
  | paired {tail} : Pull rot old b a tail → Spliced rot a b old tail
  | distinct {x y tail rest} : y≠a → Pull rot old b y tail → Pull rot tail a x rest →
      Spliced rot a b old (rest++[(x,y)])

/-- Execute one literal adjacent cancellation at the band level.
The matching loses exactly the two outside ports, and planarity is
preserved whether they shared a band or had two different mates. -/
theorem splice (rot : Perm D) (old : List (D×D)) (nd : (used old).Nodup)
    (z : gap rot old=0) (a b : D) (ab : a≠b)
    (ha : a∈used old) (hb : b∈used old)
    (n : Nat) (pos : 0<n) (eq : (rot^n) a=b)
    (interval : ∀ j, 0<j → j<n → (rot^j) a ∉ used old) :
    ∃ next : List (D×D), (used next).Nodup ∧ gap rot next=0 ∧ Spliced rot a b old next ∧
      (∀ d, d∈used next ↔ d∈used old ∧ d≠a ∧ d≠b) := by
  obtain ⟨y,tail,p⟩ := pull_port rot old nd b hb
  have ndp := p.used_exact.nodup_iff.mp nd
  have nt := (List.nodup_cons.mp (List.nodup_cons.mp ndp).2).2
  have py : b≠y := fun e => (List.nodup_cons.mp ndp).1 (List.mem_cons.mpr (.inl e))
  by_cases same : y=a
  · subst y
    refine ⟨tail,nt,pull_zero p nd z,.paired p,?_⟩
    intro d
    rw [p.used_exact.mem_iff]
    have na : a∉used tail := (List.nodup_cons.mp (List.nodup_cons.mp ndp).2).1
    have nb : b∉used tail := fun h => (List.nodup_cons.mp ndp).1 (List.mem_cons_of_mem _ h)
    constructor
    · intro h
      exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h),
        fun e => na (e ▸ h),fun e => nb (e ▸ h)⟩
    · rintro ⟨h,nae,nbe⟩
      simpa [nae,nbe] using h
  · have atail : a∈used tail := by
      have m := p.used_exact.mem_iff.mp ha
      simpa [ab,Ne.symm same] using m
    obtain ⟨x,rest,q⟩ := pull_port rot tail nt a atail
    have before := pull_zero q nt (pull_zero p nd z)
    have full0 := pull_nodup p nd
    have orig : gap rot ((rest++[(a,x)])++[(b,y)])=0 := by
      rw [←pull_append_gap q b y full0,←p.gap_exact]
      exact z
    have all : (used old).Perm (b::y::a::x::used rest) :=
      p.used_exact.trans ((q.used_exact.cons y).cons b)
    have distinct := all.nodup_iff.mp nd
    have nf := (used_pair_end (rest++[(a,x)]) b y).trans
      (((used_pair_end rest a x).cons y).cons b)
    have full : (used ((rest++[(a,x)])++[(b,y)])).Nodup :=
      nf.nodup_iff.mpr distinct
    have mid := delete_last_zero rot (rest++[(a,x)]) b y (proper_of_used full) orig
    have nod := List.nodup_cons.mp distinct
    have ny := List.nodup_cons.mp nod.2
    have na := List.nodup_cons.mp ny.2
    have nx := List.nodup_cons.mp na.2
    have ax : a≠x := fun h => na.1 (List.mem_cons.mpr (.inl h))
    have xy : x≠y := fun h => ny.1 (List.mem_cons_of_mem _ (List.mem_cons.mpr (.inl h.symm)))
    have newnd : (used (rest++[(x,y)])).Nodup := by
      apply (used_pair_end rest x y).nodup_iff.mpr
      exact List.nodup_cons.mpr ⟨by simp [xy,nx.1],
        List.nodup_cons.mpr ⟨fun h => ny.1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)),nx.2⟩⟩
    have sub (d : D) (h : d∈ used (rest++[(a,x)])) : d∈used old := by
      apply all.mem_iff.mpr
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ((used_pair_end rest a x).mem_iff.mp h))
    have fre : bandPerm rest a=a :=
      unused_band rest a (fun h => na.1 (List.mem_cons_of_mem _ h))
    have ign (j : Nat) (jp : 0<j) (jn : j<n) :
        bandPerm (rest++[(a,x)]) ((rot^j) a)=(rot^j) a :=
      unused_band _ _ (fun h => interval j jp jn (sub _ h))
    have nz := inactive_interval_smoothing_zero rot rest a b x y n pos eq ax py xy fre ign before mid orig
    refine ⟨rest++[(x,y)],newnd,nz,.distinct same p q,?_⟩
    intro d
    rw [(used_pair_end rest x y).mem_iff,all.mem_iff]
    have inA : a∉used rest := fun h => na.1 (List.mem_cons_of_mem _ h)
    have inB : b∉used rest := fun h => nod.1 (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
    have xB : x≠b := fun h => nod.1 (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons.mpr (.inl h.symm))))
    have yB : y≠b := Ne.symm py
    constructor
    · intro h
      refine ⟨?_,?_,?_⟩
      · simp only [List.mem_cons] at h ⊢
        tauto
      · intro e; subst d; simp [ax,Ne.symm same,inA] at h
      · intro e; subst d; simp [Ne.symm xB,Ne.symm yB,inB] at h
    · rintro ⟨h,ae,be⟩
      simp only [List.mem_cons,ae,be,false_or] at h ⊢
      tauto

#print axioms splice
end AK3.SSeven.FreeCap.Seam
