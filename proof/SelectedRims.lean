import LiveVertexOrbits
import EmptyOrbits

namespace AK3.SSeven.FreeCap.RawChart
open Equiv SewnCount Scaffold Surgery BandOverlay BandDeletion Seam CapSchedule ScaffoldBands SlotPrune Switch ComponentCensus
open LiteralMirror LiveBoundary
open Anchored (stable rowWord)
open SeamBoundary (retained stableBand)

variable {ds : List Cell} {p : Perm (Augmented ds)}
  {es : BandList ds} {live : FaceId ds → Prop}

theorem retained_used_keep (s : Live ds p es live) (a : Augmented ds)
    (h : a∈used (retained ds es)) : LiveKeep live a := by
  obtain ⟨⟨x,y⟩,b,hit⟩ := used_mem.mp h
  have e := List.mem_filter.mp b
  have sx : (exactLabel ds x).1=1 := of_decide_eq_true e.2
  have sy : (exactLabel ds y).1=1 := by
    have r := s.signed x (used_mem.mpr ⟨(x,y),e.1,.inl rfl⟩)
    rw [(partners es s.matching x y e.1).1] at r
    have eq := congrArg Prod.fst r
    exact eq.trans sx
  have mem : a∈used es := used_mem.mpr ⟨(x,y),e.1,hit⟩
  have st : (exactLabel ds a).1=1 := hit.elim (fun q=>q.symm ▸ sx) (fun q=>q.symm ▸ sy)
  rcases a with d|j
  · exact False.elim (s.noAux d mem)
  · exact ⟨(s.inner j).mp mem,st⟩

theorem rim_without_stable_isolated (s : Live ds p es live) (d a : Augmented ds)
    (missing : ¬∃ q : LiveStable live, rimAt p es q.val=(Quotient.mk _ d : Rim p es))
    (conn : cls p (retained ds es) d=cls p (retained ds es) a) :
    ¬LiveKeep live a := by
  let tr := retained ds es
  let K := LiveKeep live
  let A := bandPerm tr
  have fixed (x : Augmented ds) (no : ¬K x) : A x=x :=
    unused_band _ _ (fun hx=>no (retained_used_keep s x hx))
  have no (x : Augmented ds) (h : (p*A).SameCycle d x) : ¬K x := by
    intro hit
    rcases x with x|j
    · exact hit
    · exact missing ⟨⟨j,hit⟩,Quotient.sound h.symm⟩
  have miss : Miss (p*A) K d := by
    intro n
    exact no _ ⟨n,by rw [zpow_natCast]⟩
  have missP : Miss p K d := (misses_same p A K fixed).mpr miss
  have none (x : Augmented ds) (h : p.SameCycle d x) : ¬K x :=
    no _ ((missing_cycle_same p A K fixed missP).mp h)
  have cycl : p.SameCycle d a := by
    have e := Quotient.exact conn
    have inv : Relation.EqvGen (link p tr) d a := e
    have prop {x y : Augmented ds} (r : link p tr x y) :
        p.SameCycle d x ↔ p.SameCycle d y := by
      rcases r with rfl|ed
      · have h : p.SameCycle x (p x) := ⟨1,by simp⟩
        exact ⟨fun e=>e.trans h,fun e=>e.trans h.symm⟩
      · constructor
        · intro hx
          exact False.elim (none x hx (retained_used_keep s x (used_mem.mpr ⟨(x,y),ed,.inl rfl⟩)))
        · intro hy
          exact False.elim (none y hy (retained_used_keep s y (used_mem.mpr ⟨(x,y),ed,.inr rfl⟩)))
    have G {x y : Augmented ds} (e : Relation.EqvGen (link p tr) x y) :
        p.SameCycle d x ↔ p.SameCycle d y := by
      induction e with
      | rel _ _ r => exact prop r
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih jh => exact ih.trans jh
    exact (G inv).mp (⟨0,by simp⟩)
  exact none _ cycl

theorem selected_rim_hits (s : Live ds p es live) (k : Solid p es)
    (seed : LiveStable live) (hseed : fTag p (retained ds es) (rimAt p es seed.val)=k)
    (b : Rim p es) (hb : fTag p (retained ds es) b=k) :
    ∃ a : LiveStable live, rimAt p es a.val=b := by
  by_contra hn
  induction b using Quotient.inductionOn with
  | _ d =>
    have conn : cls p (retained ds es) d=cls p (retained ds es) (.inr seed.val) :=
      hb.trans hseed.symm
    exact rim_without_stable_isolated s d (.inr seed.val) hn conn seed.property

noncomputable def selectedVertexRimEquiv (s : Live ds p es live) (k : Solid p es)
    (seed : LiveStable live) (hseed : fTag p (retained ds es) (rimAt p es seed.val)=k) :
    {o : Orbits (vertexPerm s) // fTag p (retained ds es) (rimFromVertex s o)=k} ≃
    {b : Rim p es // fTag p (retained ds es) b=k} :=
  Equiv.ofBijective (fun o => ⟨rimFromVertex s o.val,o.property⟩) (by
    constructor
    · intro a b eq
      exact Subtype.ext (rimFromVertex_inj s (congrArg Subtype.val eq))
    · intro b
      obtain ⟨a,h⟩ := selected_rim_hits s k seed hseed b.val b.property
      let o : Orbits (vertexPerm s) := Quotient.mk _ a
      have tag : fTag p (retained ds es) (rimFromVertex s o)=k :=
        (congrArg (fTag p (retained ds es)) h).trans b.property
      exact ⟨⟨o,tag⟩,Subtype.ext h⟩)

#print axioms selected_rim_hits
#print axioms selectedVertexRimEquiv
end AK3.SSeven.FreeCap.RawChart
