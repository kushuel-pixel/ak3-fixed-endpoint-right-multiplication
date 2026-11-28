import ChosenEulerAfterSuppression
import RimPhase
import FiberConnected

namespace AK3.SSeven.FreeCap.RawChart
open Equiv SewnCount Scaffold Surgery BandOverlay BandDeletion Seam CapSchedule ScaffoldBands SlotPrune Switch ComponentCensus
open LiveBoundary
open SeamBoundary (retained)
open Curvature hiding tape

variable {ds : List Cell} {p : Perm (Augmented ds)}
  {es : BandList ds} {live : FaceId ds → Prop}

theorem chosen_connected (s : Live ds p es live) (k : Solid p es) :
    (chosenDarts s k).Connected := by
  intro P inh Fwd Opp d
  -- The quantified closure conditions in DartPerms.Connected are
  -- ordered by the opposite operation first, then the face operation.
  let S := chosenDarts s k
  let tr := retained ds es
  let port (a : ChosenDart p es live k) : Augmented ds := .inr a.val.val
  have pstep (a b : ChosenDart p es live k) (h : p.SameCycle (port a) (port b)) :
      P a → P b := by
    have Q := (face_same_iff_row s a.val b.val).mpr (Quotient.sound h)
    have qc : S.forward.SameCycle a b :=
      (fiber_same (actualDarts s).forward (dartTag p es) (forward_tag s) k a b).mpr Q
    obtain ⟨n,_,hn⟩ := qc.exists_pow_eq'
    intro pa
    have pf (n : Nat) : P ((S.forward^n) a) := by
      induction n with
      | zero => exact pa
      | succ n ih => rw [pow_succ',Perm.mul_apply]; exact Opp _ ih
    exact hn ▸ pf n
  let Raw := CellPorts p tr k
  let Q (x : Raw) : Prop := ∃ a : ChosenDart p es live k, p.SameCycle (port a) x.val ∧ P a
  have tagPort (a : ChosenDart p es live k) : cls p tr (port a)=k := a.property
  have edgeHop (a b : Raw) (m : (a.val,b.val)∈tr) : Q a ↔ Q b := by
    have ma := retained_used_keep s a.val (used_mem.mpr ⟨(a.val,b.val),m,.inl rfl⟩)
    have mb := retained_used_keep s b.val (used_mem.mpr ⟨(a.val,b.val),m,.inr rfl⟩)
    let i := (keepEquiv live).symm ⟨a.val,ma⟩
    let j := (keepEquiv live).symm ⟨b.val,mb⟩
    have ia : (Sum.inr i.val : Augmented ds)=a.val := by
      exact congrArg (fun z : Subtype (LiveKeep live) => z.val)
        ((keepEquiv live).apply_symm_apply ⟨a.val,ma⟩)
    have jb : (Sum.inr j.val : Augmented ds)=b.val := by
      exact congrArg (fun z : Subtype (LiveKeep live) => z.val)
        ((keepEquiv live).apply_symm_apply ⟨b.val,mb⟩)
    let x : ChosenDart p es live k := ⟨i,by change cls p tr (.inr i.val)=k; rw [ia]; exact a.property⟩
    let y : ChosenDart p es live k := ⟨j,by change cls p tr (.inr j.val)=k; rw [jb]; exact b.property⟩
    have px : port x=a.val := ia
    have py : port y=b.val := jb
    have whole := split_nd s
    change (used (tr ++ SeamBoundary.erased ds es)).Nodup at whole
    rw [used_append] at whole
    have nd := (List.nodup_append.mp whole).1
    have band : S.opposite x=y := by
      apply Subtype.ext
      apply Subtype.ext
      have t := stableMate_eq s i
      rw [←stable_retained_partner s i,ia,(partners _ nd _ _ m).1,←jb] at t
      exact Sum.inr.inj t.symm
    constructor
    · rintro ⟨w,h,pw⟩
      have xxx : P x := pstep w x (px.symm ▸ h) pw
      exact ⟨y,py.symm ▸ (⟨0,by simp⟩ : p.SameCycle b.val b.val),band ▸ Fwd x xxx⟩
    · rintro ⟨w,h,pw⟩
      have yyy : P y := pstep w y (py.symm ▸ h) pw
      have b' : S.opposite y=x := by rw [←band]; exact S.opp_invol x
      exact ⟨x,px.symm ▸ (⟨0,by simp⟩ : p.SameCycle a.val a.val),b' ▸ Fwd y yyy⟩
  have step {a b : Raw} (h : link p tr a.val b.val) : Q a ↔ Q b := by
    rcases h with h|h
    · have e : p.SameCycle a.val b.val := ⟨1,by simpa using h.symm⟩
      exact ⟨fun ⟨x,h,hx⟩=>⟨x,h.trans e,hx⟩,fun ⟨x,h,hx⟩=>⟨x,h.trans e.symm,hx⟩⟩
    · exact edgeHop a b h
  obtain ⟨a,ha⟩ := inh
  let ra : Raw := ⟨port a,tagPort a⟩
  let rd : Raw := ⟨port d,tagPort d⟩
  have eq {x y : Raw} (e : Relation.EqvGen (fun s t : Raw => link p tr s.val t.val) x y) : Q x ↔ Q y := by
    induction e with
    | rel _ _ e => exact step e
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih jh => exact ih.trans jh
  obtain ⟨b,bd,hb⟩ := (eq (fiber_connected p tr k ra rd)).mp ⟨a,⟨0,by simp [ra]⟩,ha⟩
  exact pstep b d bd hb

#print axioms chosen_connected
end AK3.SSeven.FreeCap.RawChart
