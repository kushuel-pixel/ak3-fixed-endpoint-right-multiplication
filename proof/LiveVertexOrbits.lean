import LiveVertexReturn

namespace AK3.SSeven.FreeCap.RawChart
open Equiv SewnCount Scaffold Surgery BandOverlay BandDeletion Seam CapSchedule ScaffoldBands SlotPrune Switch
open LiteralMirror LiveBoundary
open Anchored (stable rowWord)
open SeamBoundary (retained)
open Curvature hiding tape

variable {ds : List Cell} {p : Perm (Augmented ds)}
  {es : BandList ds} {live : FaceId ds → Prop}

noncomputable def vertexPerm (s : Live ds p es live) : Perm (LiveStable live) :=
  (actualDarts s).forward * (actualDarts s).opposite

theorem vertex_prune_commutes (s : Live ds p es live) (a : LiveStable live) :
    keepEquiv live (vertexPerm s a)=
      prune (faces p (retained ds es)) (LiveKeep live) (keepEquiv live a) := by
  obtain ⟨hn,hout⟩ := live_vertex_first s a
  let r := faces p (retained ds es)
  let a' := keepEquiv live a
  let d := distanceAfter (rowWord (stableMate s a).val.1) (stableMate s a).val.2.val
  have hlen : len r (LiveKeep live) a'=d :=
    first_length_unique (LiveKeep live) (len_spec r (LiveKeep live) a') hn
  apply Subtype.ext
  change Sum.inr ((actualDarts s).vertex a).val=(prune r (LiveKeep live) a').val
  rw [prune_spec,hlen]
  exact hout.symm

theorem vertex_same_iff_rim (s : Live ds p es live) (a b : LiveStable live) :
    (vertexPerm s).SameCycle a b ↔ rimAt p es a.val=rimAt p es b.val := by
  let e := keepEquiv live
  let q := prune (faces p (retained ds es)) (LiveKeep live)
  have pow (n : Nat) (x : LiveStable live) :
      e (((vertexPerm s)^n) x)=(q^n) (e x) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ',pow_succ',Perm.mul_apply,Perm.mul_apply,vertex_prune_commutes,ih]
  have cyc : (vertexPerm s).SameCycle a b ↔ q.SameCycle (e a) (e b) := by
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

noncomputable def rimFromVertex (s : Live ds p es live) (o : Orbits (vertexPerm s)) : Rim p es :=
  Quotient.lift (fun a : LiveStable live => rimAt p es a.val)
    (fun a b h => (vertex_same_iff_rim s a b).mp h) o

theorem rimFromVertex_inj (s : Live ds p es live) : Function.Injective (rimFromVertex s) := by
  intro a b e
  induction a using Quotient.inductionOn with
  | _ a =>
    induction b using Quotient.inductionOn with
    | _ b => exact Quotient.sound ((vertex_same_iff_rim s a b).mpr e)

theorem rimFromVertex_range (s : Live ds p es live) (b : Rim p es) :
    (∃ o, rimFromVertex s o=b) ↔ ∃ a : LiveStable live, rimAt p es a.val=b := by
  constructor
  · rintro ⟨o,h⟩
    induction o using Quotient.inductionOn with
    | _ a => exact ⟨a,h⟩
  · rintro ⟨a,h⟩
    exact ⟨Quotient.mk _ a,h⟩

#print axioms vertex_same_iff_rim
#print axioms rimFromVertex_inj
end AK3.SSeven.FreeCap.RawChart
