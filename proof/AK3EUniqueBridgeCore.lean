import AK3TerminalSPSME3Walk

namespace AK3.EUniqueBridge
open Verify.AtomicSemantics (Letter Word)
open AK3.Terminal.SPSM.E3Graph
open FreeGroup
variable {V : Type} (G : Graph V)

def Readable (s : V) (w : Word) : Prop := ∃ t, G.walk s w=some t

/-- There really is a readable start, and it is the only one. -/
def UniqueStart (w : Word) : Prop := ∃ s, Readable G s w ∧
  ∀ t, Readable G t w → t=s

theorem walk_same_end_iff {a b p q : V} {w : Word}
    (h : G.walk a w=some p) (h' : G.walk b w=some q) : a=b ↔ p=q := by
  constructor
  · rintro rfl
    exact Option.some.inj (h.symm.trans h')
  · rintro rfl
    exact Option.some.inj ((walk_inv G h).symm.trans (walk_inv G h'))

theorem unique_inv {w : Word} (hw : UniqueStart G w) :
    UniqueStart G (invRev w) := by
  obtain ⟨a,⟨b,hab⟩,hu⟩ := hw
  refine ⟨b,⟨a,walk_inv G hab⟩,?_⟩
  rintro c ⟨d,hcd⟩
  have hd := walk_inv G hcd
  rw [invRev_invRev] at hd
  have e : d=a := hu d ⟨c,hd⟩
  exact (walk_same_end_iff G hd hab).mp e

theorem unique_inv_iff (w : Word) :
    UniqueStart G (invRev w) ↔ UniqueStart G w := by
  constructor
  · intro h
    simpa only [invRev_invRev] using unique_inv G h
  · exact unique_inv G

/-- Any two synchronous readings of a word containing the unique marker
    already start at the same vertex. There is no off-diagonal occurrence. -/
theorem unique_factor_forces_diagonal {pre w post : Word} {a b p q : V}
    (hw : UniqueStart G w)
    (ha : G.walk a (pre++w++post)=some p) (hb : G.walk b (pre++w++post)=some q) :
    a=b ∧ p=q := by
  obtain ⟨_,hpa,_⟩ := walk_split G ha
  obtain ⟨_,hpb,_⟩ := walk_split G hb
  obtain ⟨u,hau,hua⟩ := walk_split G hpa
  obtain ⟨v,hbv,hvb⟩ := walk_split G hpb
  obtain ⟨s,_,hs⟩ := hw
  have e := (hs u ⟨_,hua⟩).trans (hs v ⟨_,hvb⟩).symm
  have e' := (walk_same_end_iff G hau hbv).mpr e
  exact ⟨e',(walk_same_end_iff G ha hb).mp e'⟩

theorem unique_factor_extends {pre w post : Word} (hw : UniqueStart G w)
    (he : ∃ s, Readable G s (pre++w++post)) : UniqueStart G (pre++w++post) := by
  obtain ⟨a,p,hp⟩ := he
  refine ⟨a,⟨p,hp⟩,?_⟩
  rintro b ⟨q,hq⟩
  exact (unique_factor_forces_diagonal G hw hq hp).1

theorem no_offDiagonal_bridge_factor {bridge w pre post : Word} {a b p q : V}
    (hw : UniqueStart G w)
    (hfactor : bridge=pre++w++post ∨ bridge=pre++invRev w++post)
    (hd : a≠b) (ha : G.walk a bridge=some p) (hb : G.walk b bridge=some q) : False := by
  rcases hfactor with h|h
  · subst bridge
    exact hd (unique_factor_forces_diagonal G hw ha hb).1
  · subst bridge
    exact hd (unique_factor_forces_diagonal G (unique_inv G hw) ha hb).1

open Lean in
run_cmd do
  for d in [``walk_same_end_iff,``unique_inv_iff,``unique_factor_forces_diagonal,
      ``unique_factor_extends,``no_offDiagonal_bridge_factor] do
    unless (← Lean.collectAxioms d).all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {d}"
end AK3.EUniqueBridge
