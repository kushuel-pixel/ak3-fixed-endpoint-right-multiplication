import StableEuler
namespace AK3.SSeven.FreeCap.RawChart
open Equiv SewnCount Scaffold Surgery BandOverlay BandDeletion Seam CapSchedule ScaffoldBands SlotPrune Switch ComponentCensus
open LiteralMirror LiveBoundary
open Anchored (stable rowWord)
open SeamBoundary (retained)
open Curvature hiding tape
open scoped Classical
variable {ds : List Cell} {p : Perm (Augmented ds)}
  {es : BandList ds} {live : FaceId ds → Prop}

abbrev rowAt (p : Perm (Augmented ds)) (i : Place ds) : Orbits p := Quotient.mk _ (.inr i)

theorem next_prune_commutes (s : Live ds p es live) (a : LiveStable live) :
    keepEquiv live ((actualDarts s).forward a)=prune p (LiveKeep live) (keepEquiv live a) := by
  let j := a.val
  let d := distanceAfter (rowWord j.1) j.2.val
  have data := chart_next_actual s j a.property.1 a.property.2
  have eq : (p^d) (.inr j)=.inr (chartNext j) := data.2.2.1
  have hd : First p (LiveKeep live) (.inr j) d := by
    have lo : 2≤d := data.1
    refine ⟨by omega,?_,?_⟩
    · rw [eq]
      exact (faceNext a).property
    · intro n nz lt h
      have no := data.2.2.2 n nz lt
      rw [live_pow s j a.property.1] at no h
      have yes : isT (exactLabel ds (.inr ((faceForward ds^n) j)))=true := decide_eq_true h.2
      rw [yes] at no
      cases no
  have ll := first_length_unique (LiveKeep live) (len_spec p (LiveKeep live) (keepEquiv live a)) hd
  apply Subtype.ext
  change Sum.inr (chartNext j)=(prune p (LiveKeep live) (keepEquiv live a)).val
  rw [prune_spec,ll]
  exact eq.symm

theorem face_same_iff_row (s : Live ds p es live) (a b : LiveStable live) :
    (actualDarts s).forward.SameCycle a b ↔ rowAt p a.val=rowAt p b.val := by
  let e := keepEquiv live
  let q := prune p (LiveKeep live)
  have pow (n : Nat) (x : LiveStable live) :
      e (((actualDarts s).forward^n) x)=(q^n) (e x) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ',pow_succ',Perm.mul_apply,Perm.mul_apply,next_prune_commutes,ih]
  have cyc : (actualDarts s).forward.SameCycle a b ↔ q.SameCycle (e a) (e b) := by
    constructor
    · intro h
      obtain ⟨n,_,e'⟩ := h.exists_pow_eq'
      exact ⟨n,by rw [zpow_natCast,←pow,e']⟩
    · intro h
      obtain ⟨n,_,e'⟩ := h.exists_pow_eq'
      exact ⟨n,by rw [zpow_natCast]; exact e.injective ((pow n a).trans e')⟩
  rw [cyc,project_same]
  constructor
  · intro h
    exact Quotient.sound h
  · intro h
    exact Quotient.exact h

noncomputable def rowFromFace (s : Live ds p es live) (o : Orbits (actualDarts s).forward) : Orbits p :=
  Quotient.lift (fun a : LiveStable live => rowAt p a.val)
    (fun a b h => (face_same_iff_row s a b).mp h) o

theorem rowFromFace_inj (s : Live ds p es live) : Function.Injective (rowFromFace s) := by
  intro a b e
  induction a using Quotient.inductionOn with
  | _ a =>
    induction b using Quotient.inductionOn with
    | _ b => exact Quotient.sound ((face_same_iff_row s a b).mpr e)

theorem rowFromFace_range (s : Live ds p es live) (b : Orbits p) :
    (∃ o, rowFromFace s o=b) ↔ ∃ a : LiveStable live, rowAt p a.val=b := by
  constructor
  · rintro ⟨o,h⟩
    induction o using Quotient.inductionOn with
    | _ a => exact ⟨a,h⟩
  · rintro ⟨a,h⟩
    exact ⟨Quotient.mk _ a,h⟩


theorem chosen_faces_count (s : Live ds p es live) (k : Solid p es)
    (seed : LiveStable live) (hs : dartTag p es seed=k) :
    Nat.card (Orbits (chosenDarts s k).forward)=Nat.card (Fiber (vTag p (retained ds es)) k) := by
  let e := orbitFiberEquiv (actualDarts s).forward (dartTag p es) (forward_tag s) k
  have tag (o : Orbits (actualDarts s).forward) :
      tagOrbit (actualDarts s).forward (dartTag p es) (forward_tag s) o =
        vTag p (retained ds es) (rowFromFace s o) := by
    induction o using Quotient.inductionOn with
    | _ d => rfl
  have e' : Fiber (tagOrbit (actualDarts s).forward (dartTag p es) (forward_tag s)) k ≃
    Fiber (vTag p (retained ds es)) k := Equiv.ofBijective
      (fun o => ⟨rowFromFace s o.val,(tag o.val).symm.trans o.property⟩) (by
        constructor
        · intro a b eq
          exact Subtype.ext (rowFromFace_inj s (congrArg Subtype.val eq))
        · intro b
          obtain ⟨r,hr⟩ := b
          induction r using Quotient.inductionOn with
          | _ d =>
            let a : CellPorts p (retained ds es) k := ⟨d,hr⟩
            have h := selected_no_rotation_miss s k seed hs a
            have hit : ∃ n, LiveKeep live ((p^n) d) := by
              by_contra! ne
              exact h ne
            obtain ⟨n,hn⟩ := hit
            let q := (keepEquiv live).symm ⟨(p^n) d,hn⟩
            have qr : (keepEquiv live q).val=(p^n) d :=
              congrArg (fun x : Subtype (LiveKeep live) => x.val) ((keepEquiv live).apply_symm_apply ⟨(p^n) d,hn⟩)
            let o : Orbits (actualDarts s).forward := Quotient.mk _ q
            have same : rowFromFace s o=(Quotient.mk _ d : Orbits p) := by
              apply Quotient.sound
              change p.SameCycle (keepEquiv live q).val d
              rw [qr]
              exact (show p.SameCycle d ((p^n) d) from ⟨n,by rw [zpow_natCast]⟩).symm
            exact ⟨⟨o,(tag o).trans (same ▸ hr)⟩,Subtype.ext same⟩)
  exact Nat.card_congr (e.trans e')

#print axioms chosen_faces_count
end AK3.SSeven.FreeCap.RawChart
