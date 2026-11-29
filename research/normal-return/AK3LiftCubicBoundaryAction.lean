import AK3LiftCubicSecondTrial

/-! A characteristic-three quotient action using the degree-31 factor of the middle relation. -/
namespace AK3.Lift.CubicBoundaryAction

open scoped commutatorElement
open AK3.Lift.DeepReturn AK3.Lift.MiddleWord AK3.Lift.RowBlocks
open CubicTarget CubicConjugators CubicTrial PackedMatrix
open CubicSecondTrial (MatrixReading)
open SingleCorrection (dx)

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

private abbrev T := Table 63 3
private instance : Fact (3 < base) := ⟨by decide⟩
private instance : Fact (63*(3*3) < base) := ⟨by decide⟩

private def trit (a i : ℕ) := a / 3^i % 3

/-- The coefficients of t^31, starting at the constant term. -/
private def reduction : Array ℕ := #[2,2,0,2,1,1,1,0,2,2,2,0,2,1,0,0,2,0,1,2,0,0,0,1,0,0,0,1,2,1,1]

private def shift (a : ℕ) : ℕ :=
  (List.range 31).foldr (fun i v =>
    ((if i=0 then 0 else trit a (i-1)) + trit a 30 * reduction[i]!) % 3 + 3*v) 0

private def columns (a : ℕ) := ((List.range 31).foldl (fun (s : ℕ × Array ℕ) _ =>
  (shift s.1, s.2.push s.1)) (a,#[])).2

/-- Two coordinates over the degree-31 algebra and the common homogeneous coordinate. -/
private def blocks (a b c d e : ℕ) : T :=
  let ca := columns a
  let cb := columns b
  let cd := columns d
  Table.from 63 3 fun i j =>
    if i < 31 then
      if j < 31 then trit ca[j]! i else if j < 62 then trit cb[j-31]! i else trit c i
    else if i < 62 then
      if j < 31 then 0 else if j < 62 then trit cd[j-31]! (i-31) else trit e (i-31)
    else if j=62 then 1 else 0

private def stored (a : Array ℕ) (hn : a.size = 63 := by decide +kernel)
    (hc : (⟨a,hn⟩ : Grid 63) = build 63 3 (fun i j => entry 3 a[i]! j) := by decide +kernel) : T :=
  ⟨⟨a,hn⟩,_,hc⟩

local macro "tri(" a:num "," b:num "," c:num "," d:num "," e:num ")" : term =>
  `(stored (eval% (blocks $a $b $c $d $e).rows.toArray))

private def xMat := tri(81,0,0,27,0)
private def xiMat := tri(419835274246339,0,0,611234390485735,0)
private def yMat := tri(282429536481,387420489,325116466098775,387420489,1)
private def yiMat := tri(584022434683537,341640371125640,389971331001422,412222841433347,206678095016542)

private def unit (a b : T) (l : a*b = 1 := by decide +kernel)
    (r : b*a = 1 := by decide +kernel) : Tˣ := ⟨a,b,l,r⟩

def at63 : F →* Tˣ := FreeGroup.lift fun i => if i=0 then unit xMat xiMat else unit yMat yiMat

private abbrev Reading := MatrixReading at63
local infixl:70 " ⋄ " => MatrixReading.mul
private def rx : Reading X := ⟨xMat,rfl⟩
def ry : Reading Y := ⟨yMat,rfl⟩
private def rxi : Reading X⁻¹ := rx.rev xiMat
def ryi : Reading Y⁻¹ := ry.rev yiMat
def rr : Reading r :=
  ((rx.pow 2 ⋄ ryi.pow 5 ⋄ rxi ⋄ ry.pow 5).cache tri(81,11795346555267,211838474542374,27,92580839494950)).rename (by rw [r_form]; group)
private def rri : Reading r⁻¹ := rr.rev tri(419835274246339,462723923613900,586415770529230,611234390485735,130571961283212)

def re : Reading e :=
  ((rx.pow 2 ⋄ ryi ⋄ rxi ⋄ ry).cache tri(81,458425835972504,379738723096167,27,63345548420370)).rename (e_form.symm)
private def rei : Reading e⁻¹ := re.rev tri(419835274246339,434356100646245,398113167271171,611234390485735,522287250258642)

private def ra : Reading dx :=
  (rx ⋄ rr ⋄ rxi ⋄ rri).cache tri(1,228794857526555,599530030091994,1,66524110767601)

private def rf : Reading f :=
  ((rxi ⋄ ry.pow 3 ⋄ rx ⋄ ryi.pow 4).cache tri(584022434683537,567721452436707,95544339206417,412222841433347,513953931956557)).rename (by rw [f_form]; group)

def rz : Reading trialWord :=
  ((rxi.pow 5 ⋄ ryi.pow 4 ⋄ rx.pow 29).cache tri(1,307879306046252,10106803699413,1,39546827681729)).rename (by unfold trialWord; group)
private def rzi : Reading trialWord⁻¹ := rz.rev tri(1,615711947830411,172569680774933,1,55364794341550)

def rd : Reading discrepancy :=
  (rz ⋄ rr ⋄ rzi ⋄ rei).cache tri(1,0,530770652071201,1,0)

private theorem relations : at63 cube = 1 ∧ at63 middle = 1 := by
  constructor <;> apply Units.ext
  · exact (ra.pow 3).sound.trans (by decide +kernel)
  · let a := rf ⋄ rr.pow 6 ⋄ (ry ⋄ ra.pow 2 ⋄ ryi ⋄ ra)
    have eq : f*r^6*(Y*dx^2*Y⁻¹*dx) = middle := by
      simp [middle,v,CubicCover.correction,powerCandidate]
    rw [← eq]
    exact a.sound.trans (by decide +kernel)

def fromQ : Q →* Tˣ := QuotientGroup.lift _ at63
  (Subgroup.normalClosure_le_normal (by
    refine Set.insert_subset ?_ (Set.insert_subset ?_ (Set.singleton_subset_iff.mpr ?_))
    · exact relations.2
    · change at63 ⁅cube,X⁆ = 1
      simp [map_commutatorElement,relations.1]
    · change at63 ⁅cube,Y⁆ = 1
      simp [map_commutatorElement,relations.1]))

theorem fromQ_project (w : F) : fromQ (CubicTarget.project w) = at63 w := rfl

def rdi : Reading discrepancy⁻¹ := rd.rev tri(1,0,372569752921025,1,0)

open Lean in
run_cmd do
  let axs ← collectAxioms ``fromQ
  unless axs.all ([``propext,``Classical.choice,``Quot.sound].contains ·) do
    throwError m!"Unexpected axiom for fromQ: {axs}"

end AK3.Lift.CubicBoundaryAction
