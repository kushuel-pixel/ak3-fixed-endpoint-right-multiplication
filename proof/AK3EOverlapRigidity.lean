import AK3EOverlapCrossFactor
import AK3EMixedUnique
import AK3ESignedSwitchSync

namespace AK3.ESymbolic.Overlap
open Verify.AtomicSemantics (Letter Word)
open AK3.Terminal.SPSM.E3Graph
open AK3.EUniqueBridge
open Long
open FreeGroup (invRev)

def Factor (a w : Word) : Prop := ∃ p q, w=p++a++q

theorem no_unique_factor {T : Type} {G : Graph T} {s t u v : T} {a w : Word}
    (unique : UniqueStart G a) (neq : s≠t)
    (hs : G.walk s w=some u) (ht : G.walk t w=some v) :
    ¬ Factor a w := by
  rintro ⟨p,q,rfl⟩
  exact neq ((unique_factor_forces_diagonal G unique hs ht).1)

theorem inverse_factor {a w : Word} (h : Factor a (invRev w)) : Factor (invRev a) w := by
  obtain ⟨p,q,e⟩ := h
  have z := congrArg invRev e
  rw [FreeGroup.invRev_invRev,FreeGroup.invRev_append,FreeGroup.invRev_append] at z
  exact ⟨invRev q,invRev p,by simpa only [List.append_assoc] using z⟩

def BridgeMarker (n : Nat) (L : Nat → Letter) (m : Word) : Prop :=
  ∀ b, Walk (BridgeStep n L false) (pos n 0) b (pos n n) → Factor m b

theorem marker_in_forward_factor {n L m w} (M : BridgeMarker n L m)
    (C : CompleteFactor n L w) : Factor m w := by
  obtain ⟨p,b,q,e,B⟩ := C
  obtain ⟨l,r,h⟩ := M b B
  exact ⟨p++l,r++q,by simp only [e,h,List.append_assoc]⟩

theorem mixed_marker (f : Mixed.Family) (z : Word) :
    BridgeMarker z.length (Mixed.tape f z) z := by
  intro b h
  obtain ⟨p,q,e⟩ := mixed_complete_factor_eq
    (show CompleteFactor z.length (Mixed.tape f z) b from ⟨[],b,[],by simp,h⟩)
  exact ⟨p,q,e⟩

theorem no_cross_subread {f n L m p a q s t u v r r'}
    (hL : Legal f n L) (hn : 0 < n) (M : BridgeMarker n L m)
    (U : UniqueStart (graph hL) m) (neq : s≠t)
    (S : (graph hL).walk s (p++a++q)=some u)
    (T : (graph hL).walk t (p++a++q)=some v)
    (A : (graph hL).walk (.inl r) a=some (.inl r'))
    (red : NoBack a) :
    pside r=pside r' := by
  have avoid := no_unique_factor U neq S T
  have avoidInv := no_unique_factor (unique_inv _ U) neq S T
  by_contra different
  cases er : pside r <;> cases er' : pside r'
  · exact different (er.trans er'.symm)
  · have C := leaves_left_to_right hn (asWalk hL A) red rfl rfl er er'
    have ⟨l,k,e⟩ := marker_in_forward_factor M C
    exact avoid ⟨p++l,k++q,by simp only [e,List.append_assoc]⟩
  · have C := leaves_left_to_right hn (asWalk hL (walk_inv _ A))
      (Switch.noBack_inverse red) rfl rfl er' er
    have ⟨l,k,e⟩ := inverse_factor (marker_in_forward_factor M C)
    exact avoidInv ⟨p++l,k++q,by simp only [e,List.append_assoc]⟩
  · exact different (er.trans er'.symm)

theorem no_period_factor {f n L w u v s t} (hL : Legal f n L) (hn : 0 < n)
    (i : Short.PetalStart) (sg : Bool) (neq : u≠v)
    (hu : (graph hL).walk u w=some s) (hv : (graph hL).walk v w=some t) :
    ¬ Factor (Short.period i sg) w := by
  apply no_unique_factor _ neq hu hv
  refine ⟨.inl i,⟨.inl i,long_period_closed hL i sg⟩,?_⟩
  rintro a ⟨b,h⟩
  exact ((all_positive_periods hL hn i sg a b).mp h).1

theorem strict_of_complete_prefix {T : Type} {G : Graph T} {s t u v : T} {a w : Word}
    (unique : UniqueStart G a) (neq : s≠t)
    (hs : G.walk s w=some u) (ht : G.walk t w=some v)
    (lead : w.take a.length=a.take w.length) :
    w.length < a.length := by
  by_contra h
  have eq : w.take a.length=a := lead.trans (List.take_of_length_le (by omega))
  have e : w=a++w.drop a.length := by
    exact (List.take_append_drop a.length w).symm.trans (congrArg (fun b => b++w.drop a.length) eq)
  exact no_unique_factor unique neq hs ht ⟨[],w.drop a.length,by simpa using e⟩

open Lean in
run_cmd do
  for d in [``no_unique_factor,``marker_in_forward_factor,``mixed_marker,``no_cross_subread,
      ``no_period_factor,``strict_of_complete_prefix] do
    unless (← Lean.collectAxioms d).all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {d}"
end AK3.ESymbolic.Overlap
