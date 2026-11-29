import AK3LiftCubicSecondTrial

/-! A characteristic-three quotient action on two length-three paths through the degree-14 field. -/
namespace AK3.Lift.CubicFrontierAction

open scoped commutatorElement
open AK3.Lift.DeepReturn AK3.Lift.MiddleWord AK3.Lift.RowBlocks
open CubicTarget CubicConjugators CubicTrial PackedMatrix
open CubicSecondTrial (MatrixReading)
open SingleCorrection (dx)

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

private abbrev T := Table 71 3
private instance : Fact (3 < base) := ⟨by decide⟩
private instance : Fact (71*(3*3) < base) := ⟨by decide⟩

private def trit (a i : ℕ) := a / 3^i % 3

/-- Coefficients of t¹⁴ in the original fourteen-dimensional basis. -/
private def reduction : Array ℕ := #[2,0,1,0,0,2,1,2,1,0,0,1,0,1]

private def shift (a : ℕ) : ℕ :=
  (List.range 14).foldr (fun i n =>
    ((if i=0 then 0 else trit a (i-1)) + trit a 13 * reduction[i]!) % 3 + 3*n) 0

/-- An entry is encoded by its fourteen ternary coefficients. Expand the first
five coordinates in the power basis and keep the last homogeneous coordinate. -/
private def blocks (v : Array ℕ) : T :=
  let cols := v.map fun a => ((List.range 14).foldl (fun (s : ℕ × Array ℕ) _ =>
    (shift s.1, s.2.push s.1)) (a,#[])).2
  Table.from 71 3 fun i j =>
    if i < 70 then trit (cols[(i/14)*6+j/14]!)[j%14]! (i%14)
    else if j=70 then 1 else 0

private def stored (a : Array ℕ) (hn : a.size = 71 := by decide +kernel)
    (hc : (⟨a,hn⟩ : Grid 71) = build 71 3 (fun i j => entry 3 a[i]! j) := by decide +kernel) : T :=
  ⟨⟨a,hn⟩,_,hc⟩

local macro "liftTable(" v:term ")" : term =>
  `(stored (eval% (blocks $v).rows.toArray))

private def xMat := liftTable(#[1594323,0,0,0,0,0,
      0,531441,0,0,0,0,
      0,0,19683,0,0,0,
      0,0,0,531441,0,0,
      0,0,0,0,27,0])
private def xiMat := liftTable(#[2279054,0,0,0,0,0,
      0,3305654,0,0,0,0,
      0,0,3981667,0,0,0,
      0,0,0,3305654,0,0,
      0,0,0,0,4203300,0])
private def yMat := liftTable(#[803331,4308182,392125,2157412,2326577,1415785,
      0,4308182,2299097,0,0,2380719,
      0,0,2299097,0,0,1,
      0,0,0,4308182,1683552,4734439,
      0,0,0,0,1683552,1])
private def yiMat := liftTable(#[3795459,2788257,770491,3795459,2939087,1397658,
      0,4690891,2463545,0,0,3560915,
      0,0,205292,0,0,408151,
      0,0,0,4690891,2463545,1149986,
      0,0,0,0,2461127,4686028])

private def unit (a b : T) (l : a*b = 1 := by decide +kernel)
    (r : b*a = 1 := by decide +kernel) : Tˣ := ⟨a,b,l,r⟩

def at71 : F →* Tˣ := FreeGroup.lift fun i => if i=0 then unit xMat xiMat else unit yMat yiMat

private abbrev Reading := MatrixReading at71
local infixl:70 " ⋄ " => MatrixReading.mul
private def rx : Reading X := ⟨xMat,rfl⟩
def ry : Reading Y := ⟨yMat,rfl⟩
private def rxi : Reading X⁻¹ := rx.rev xiMat
def ryi : Reading Y⁻¹ := ry.rev yiMat
def rr : Reading r :=
  ((rx.pow 2 ⋄ ryi.pow 5 ⋄ rxi ⋄ ry.pow 5).cache liftTable(#[1594323,2067722,3338024,3426844,3630217,2150645,
      0,531441,4090614,0,0,578180,
      0,0,19683,0,0,2969507,
      0,0,0,531441,1736129,3756014,
      0,0,0,0,27,4216068])).rename (by rw [r_form]; group)
private def rri : Reading r⁻¹ := rr.rev liftTable(#[2279054,2475286,1967433,4692497,1183704,2587404,
      0,3305654,1268431,0,0,3855845,
      0,0,3981667,0,0,774270,
      0,0,0,3305654,2802365,101412,
      0,0,0,0,4203300,3889587])

def re : Reading e :=
  ((rx.pow 2 ⋄ ryi ⋄ rxi ⋄ ry).cache liftTable(#[1594323,15309,44931,10935,3681045,1505444,
      0,531441,3707135,0,0,1449652,
      0,0,19683,0,0,3597105,
      0,0,0,531441,698945,3128443,
      0,0,0,0,27,2130478])).rename (e_form.symm)
private def rei : Reading e⁻¹ := re.rev liftTable(#[2279054,1975404,4594380,3418557,2925820,2388367,
      0,3305654,3189829,0,0,116204,
      0,0,3981667,0,0,2099386,
      0,0,0,3305654,4074397,2041600,
      0,0,0,0,4203300,3677023])

private def ra : Reading dx :=
  (rx ⋄ rr ⋄ rxi ⋄ rri).cache liftTable(#[1,3304488,1200572,1744116,2846209,1662667,
      0,1,1708705,0,0,569677,
      0,0,1,0,0,509121,
      0,0,0,1,509121,836266,
      0,0,0,0,1,1708705])

private def rf : Reading f :=
  ((rxi ⋄ ry.pow 3 ⋄ rx ⋄ ryi.pow 4).cache liftTable(#[3795459,306516,2247707,429324,529860,713998,
      0,4690891,4315418,0,0,1212628,
      0,0,205292,0,0,4711371,
      0,0,0,4690891,1105397,4607512,
      0,0,0,0,2461127,3854295])).rename (by rw [f_form]; group)

def rz : Reading trialWord :=
  ((rxi.pow 5 ⋄ ryi.pow 4 ⋄ rx.pow 29).cache liftTable(#[1,4714935,3110891,2459163,3122268,3513488,
      0,1,3448171,0,0,2809870,
      0,0,1,0,0,4425860,
      0,0,0,1,4425860,347259,
      0,0,0,0,1,3448171])).rename (by unfold trialWord; group)
private def rzi : Reading trialWord⁻¹ := rz.rev liftTable(#[1,2459163,3126051,4714935,3645385,1628920,
      0,1,2111186,0,0,347259,
      0,0,1,0,0,2216332,
      0,0,0,1,2216332,2809870,
      0,0,0,0,1,2111186])

def rd : Reading discrepancy :=
  (rz ⋄ rr ⋄ rzi ⋄ rei).cache liftTable(#[1,0,2672898,0,3314297,2097984,
      0,1,0,0,0,2013547,
      0,0,1,0,0,0,
      0,0,0,1,0,3486878,
      0,0,0,0,1,0])

private theorem relations : at71 cube = 1 ∧ at71 middle = 1 := by
  constructor <;> apply Units.ext
  · exact (ra.pow 3).sound.trans (by decide +kernel)
  · let a := rf ⋄ rr.pow 6 ⋄ (ry ⋄ ra.pow 2 ⋄ ryi ⋄ ra)
    have eq : f*r^6*(Y*dx^2*Y⁻¹*dx) = middle := by
      simp [middle,v,CubicCover.correction,powerCandidate]
    rw [← eq]
    exact a.sound.trans (by decide +kernel)

def fromQ : Q →* Tˣ := QuotientGroup.lift _ at71
  (Subgroup.normalClosure_le_normal (by
    refine Set.insert_subset ?_ (Set.insert_subset ?_ (Set.singleton_subset_iff.mpr ?_))
    · exact relations.2
    · change at71 ⁅cube,X⁆ = 1
      simp [map_commutatorElement,relations.1]
    · change at71 ⁅cube,Y⁆ = 1
      simp [map_commutatorElement,relations.1]))

theorem fromQ_project (w : F) : fromQ (CubicTarget.project w) = at71 w := rfl

def rdi : Reading discrepancy⁻¹ := rd.rev liftTable(#[1,0,3731700,0,1668448,3479847,
      0,1,0,0,0,3486878,
      0,0,1,0,0,0,
      0,0,0,1,0,2013547,
      0,0,0,0,1,0])

open Lean in
run_cmd do
  let axs ← collectAxioms ``fromQ
  unless axs.all ([``propext,``Classical.choice,``Quot.sound].contains ·) do
    throwError m!"Unexpected axiom for fromQ: {axs}"

end AK3.Lift.CubicFrontierAction
