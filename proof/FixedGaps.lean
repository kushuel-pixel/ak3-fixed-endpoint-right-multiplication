import BandOpposite

namespace AK3.SSeven.FreeCap.Region

variable {P : Type}
abbrev Gap (P : Type) := P × Bool
def before (p : P) : Gap P := (p,false)
def after (p : P) : Gap P := (p,true)

/-- The cross-band joins survive in the global relation even after that
band is erased in a local component. -/
inductive Global (next opp : P → P) (erased : P → Prop) : Gap P → Gap P → Prop
  | next (p) : Global next opp erased (after p) (before (next p))
  | side (p) : Global next opp erased (after p) (before (opp p))
  | erase (p) : erased p → Global next opp erased (before p) (after p)

inductive Local (next opp : P → P) (erased : P → Prop) : Gap P → Gap P → Prop
  | next (p) : Local next opp erased (after p) (before (next p))
  | side (p) : ¬erased p → Local next opp erased (after p) (before (opp p))
  | erase (p) : erased p → Local next opp erased (before p) (after p)

abbrev Regions (next opp : P → P) (erased : P → Prop) := Quot (Global next opp erased)
abbrev Boundaries (next opp : P → P) (erased : P → Prop) := Quot (Local next opp erased)
abbrev region (next opp : P → P) (erased : P → Prop) (g : Gap P) :
    Regions next opp erased := Quot.mk _ g

def toRegion (next opp : P → P) (erased : P → Prop) :
    Boundaries next opp erased → Regions next opp erased :=
  Quot.lift (region next opp erased) (by
    intro x y e
    cases e with
    | next p => exact Quot.sound (.next p)
    | side p _ => exact Quot.sound (.side p)
    | erase p h => exact Quot.sound (.erase p h))

def growRegions (next opp : P → P) {E F : P → Prop} (g : ∀ p, E p → F p) :
    Regions next opp E → Regions next opp F :=
  Quot.lift (region next opp F) (by
    intro x y e
    cases e with
    | next p => exact Quot.sound (.next p)
    | side p => exact Quot.sound (.side p)
    | erase p h => exact Quot.sound (.erase p (g p h)))

theorem grow_surjective (next opp : P → P) {E F : P → Prop} (g : ∀ p, E p → F p) :
    Function.Surjective (growRegions next opp g) := by
  intro r
  induction r using Quot.ind with
  | _ p => exact ⟨region next opp E p,rfl⟩

/-- An erased band contributes at two endpoints which are necessarily in
the same global region, on both of its sides. -/
theorem erased_one_region (next opp : P → P) (E : P → Prop)
    (closed : ∀ p, E p → E (opp p)) (p : P) (h : E p) :
    region next opp E (before p)=region next opp E (after p) ∧
    region next opp E (before p)=region next opp E (before (opp p)) ∧
    region next opp E (before p)=region next opp E (after (opp p)) := by
  have a : region next opp E (before p)=region next opp E (after p) :=
    Quot.sound (.erase p h)
  have b : region next opp E (after p)=region next opp E (before (opp p)) :=
    Quot.sound (.side p)
  have c : region next opp E (before (opp p))=region next opp E (after (opp p)) :=
    Quot.sound (.erase (opp p) (closed p h))
  exact ⟨a,a.trans b,a.trans (b.trans c)⟩

#print axioms toRegion
#print axioms grow_surjective
#print axioms erased_one_region
end AK3.SSeven.FreeCap.Region
