import ChosenConnected

namespace AK3.SSeven.FreeCap.RawChart
open Equiv SewnCount Scaffold Surgery BandOverlay BandDeletion Seam CapSchedule ScaffoldBands SlotPrune Switch ComponentCensus
open LiveBoundary
open Curvature hiding tape
open scoped Classical

theorem sameFace_along {D : Type} [Finite D] (S : DartPerms D) (a b : D) :
    S.forward.SameCycle a b ↔ ∃ n, alongDarts S a n=b := by
  constructor
  · intro h
    obtain ⟨n,_,hn⟩ := h.exists_pow_eq'
    exact ⟨n,by rw [alongDarts_perm]; exact hn⟩
  · rintro ⟨n,h⟩
    exact ⟨n,by rw [zpow_natCast,←alongDarts_perm]; exact h⟩

theorem compressed_face_same {D : Type} [Finite D] {S : DartPerms D} {R : Retains S}
    (F : FirstReturns R) (a b : KeptDart R) :
    F.compressed.forward.SameCycle a b ↔ S.forward.SameCycle a.val b.val := by
  rw [sameFace_along,sameFace_along]
  exact F.same_face a b

noncomputable def compressedFacesEquiv {D : Type} [Finite D] {S : DartPerms D} {R : Retains S}
    (F : FirstReturns R) (conn : S.Connected) (kept : ∃ d,R.keep d) :
    Orbits F.compressed.forward ≃ Orbits S.forward :=
  Equiv.ofBijective
    (Quotient.lift (fun a : KeptDart R => (Quotient.mk _ a.val : Orbits S.forward))
      (fun a b h => Quotient.sound ((compressed_face_same F a b).mp h))) (by
        constructor
        · intro a b e
          induction a using Quotient.inductionOn with
          | _ a =>
            induction b using Quotient.inductionOn with
            | _ b => exact Quotient.sound ((compressed_face_same F a b).mpr (Quotient.exact e))
        · intro b
          induction b using Quotient.inductionOn with
          | _ a =>
            let P : D → Prop := S.forward.SameCycle a
            have step (d : D) (hd : P d) : P (S.forward d) :=
              hd.trans (show S.forward.SameCycle d (S.forward d) from ⟨1,by simp⟩)
            have back (d : D) (hd : P d) : P (S.forward.symm d) :=
              hd.trans (show S.forward.SameCycle d (S.forward.symm d) from ⟨-1,by simp⟩)
            obtain ⟨d,hd,hk⟩ := face_meets_keep R conn kept P ⟨a,⟨0,by simp⟩⟩ step back
            exact ⟨Quotient.mk _ (⟨d,hk⟩ : KeptDart R),Quotient.sound hd.symm⟩)

variable {ds : List Cell} {p : Perm (Augmented ds)}
  {es : BandList ds} {live : FaceId ds → Prop}

noncomputable def chosenCompressedFaces (s : Live ds p es live) (k : Solid p es)
    (d : ChosenDart p es live k) :
    Orbits (compressedChosen s k (vertexClass s k d)).forward ≃
    Orbits (chosenDarts s k).forward :=
  compressedFacesEquiv (finiteFirstReturns (keepChosen s k (vertexClass s k d)))
    (chosen_connected s k) ⟨d,keep_exception s k d⟩

#print axioms compressedFacesEquiv
#print axioms chosenCompressedFaces
end AK3.SSeven.FreeCap.RawChart
