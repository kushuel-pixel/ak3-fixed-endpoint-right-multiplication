import AK3YCycleDouble

namespace AK3.YBoundary
open AK3.Class31Orbit (fQuot fx fy)
open AK3.WeightedExit (r r_word)
open AK3.WeightedExit.BrittonSpelling (Segment allowed eval factor)
noncomputable section

def lead (sign : Bool) : ℤ := if sign then 0 else -5
def tail (sign : Bool) : ℤ := if sign then 5 else 0

def seedSeg (sign : Bool) : List Segment :=
  if sign then [(true,0),(true,-5),(false,5)]
  else [(true,5),(false,0),(false,0)]

def follows (s : Bool) (g : ℤ) (t : Bool) : Prop := allowed (s,g) (t,0)=true
def leftOK (p : Bool) (b : ℤ) : Prop := p=false ∨ b%3=2
def rightOK (q : Bool) (c : ℤ) : Prop := q=true ∨ c%3=1

theorem seedSeg_exact (s : Bool) :
    fy^(lead s)*eval (seedSeg s)=(if s then r else r⁻¹) := by
  cases s <;>
    simp only [lead,seedSeg,eval,factor,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
      Bool.false_eq_true,ite_false,ite_true,zpow_zero,mul_one,one_mul,r_word] <;> group

theorem seedSeg_internal (s : Bool) :
    (seedSeg s).IsChain (fun a b => allowed a b=true) := by
  cases s <;> decide

theorem seedSeg_head (s : Bool) :
    (seedSeg s).head?.map Prod.fst=some true := by cases s <;> rfl

theorem seedSeg_last (s : Bool) :
    (seedSeg s).getLast?=some (false,tail s) := by cases s <;> rfl

theorem seed_self_seam (s : Bool) : follows false (tail s+lead s) true := by
  cases s <;> simp [follows,tail,lead,allowed]

/-- Four exact candidate boundaries, for either sign of the seed; p/q are
the first/last stable signs of the chosen spelling of the relative word. -/
theorem four_seams (p q seed : Bool) (b c : ℤ) (hb : leftOK p b) (hc : rightOK q c) :
    follows false (tail seed+b) p ∧
    follows q (c+lead seed) true ∧
    follows false (tail seed-c) (!q) ∧
    follows (!p) (-b+lead seed) true := by
  cases p <;> cases q <;> cases seed <;>
    simp [leftOK,rightOK,follows,allowed,lead,tail] at hb hc ⊢ <;> omega

/-- These residue tests are exact for uniform pinch-free joins of this
chosen spelling with both signed seeds, not necessary for exclusion. -/
theorem uniform_four_seams_iff (p q : Bool) (b c : ℤ) :
    (∀ seed : Bool, follows false (tail seed+b) p ∧
      follows q (c+lead seed) true ∧
      follows false (tail seed-c) (!q) ∧
      follows (!p) (-b+lead seed) true) ↔
    leftOK p b ∧ rightOK q c := by
  constructor
  · intro h
    have h0 := h false
    have h1 := h true
    cases p <;> cases q <;>
      simp [leftOK,rightOK,follows,allowed,lead,tail] at h0 h1 ⊢ <;> omega
  · rintro ⟨h,k⟩ s
    exact four_seams p q s b c h k

end
open Lean in
run_cmd do
  for d in [``seedSeg_exact,``seedSeg_internal,``seedSeg_head,``seedSeg_last,``seed_self_seam,
    ``four_seams,``uniform_four_seams_iff] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"

end AK3.YBoundary
