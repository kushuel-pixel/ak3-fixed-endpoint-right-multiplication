import AK3LiftCubicPathTable

/-! The paths (t,t³,t⁹) and (t,t⁹,t³) in the degree-14 field. -/
namespace AK3.Lift.CubicFrontierAction

open DeepReturn CubicTarget CubicConjugators CubicTrial CubicPathTable
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

private def tables : Tables where
  x := pathTable(#[1594323,0,0,0,0,0,
      0,531441,0,0,0,0,
      0,0,19683,0,0,0,
      0,0,0,531441,0,0,
      0,0,0,0,27,0])
  xi := pathTable(#[2279054,0,0,0,0,0,
      0,3305654,0,0,0,0,
      0,0,3981667,0,0,0,
      0,0,0,3305654,0,0,
      0,0,0,0,4203300,0])
  y := pathTable(#[803331,4308182,392125,2157412,2326577,1415785,
      0,4308182,2299097,0,0,2380719,
      0,0,2299097,0,0,1,
      0,0,0,4308182,1683552,4734439,
      0,0,0,0,1683552,1])
  yi := pathTable(#[3795459,2788257,770491,3795459,2939087,1397658,
      0,4690891,2463545,0,0,3560915,
      0,0,205292,0,0,408151,
      0,0,0,4690891,2463545,1149986,
      0,0,0,0,2461127,4686028])
  r := pathTable(#[1594323,2067722,3338024,3426844,3630217,2150645,
      0,531441,4090614,0,0,578180,
      0,0,19683,0,0,2969507,
      0,0,0,531441,1736129,3756014,
      0,0,0,0,27,4216068])
  ri := pathTable(#[2279054,2475286,1967433,4692497,1183704,2587404,
      0,3305654,1268431,0,0,3855845,
      0,0,3981667,0,0,774270,
      0,0,0,3305654,2802365,101412,
      0,0,0,0,4203300,3889587])
  e := pathTable(#[1594323,15309,44931,10935,3681045,1505444,
      0,531441,3707135,0,0,1449652,
      0,0,19683,0,0,3597105,
      0,0,0,531441,698945,3128443,
      0,0,0,0,27,2130478])
  ei := pathTable(#[2279054,1975404,4594380,3418557,2925820,2388367,
      0,3305654,3189829,0,0,116204,
      0,0,3981667,0,0,2099386,
      0,0,0,3305654,4074397,2041600,
      0,0,0,0,4203300,3677023])
  a := pathTable(#[1,3304488,1200572,1744116,2846209,1662667,
      0,1,1708705,0,0,569677,
      0,0,1,0,0,509121,
      0,0,0,1,509121,836266,
      0,0,0,0,1,1708705])
  f := pathTable(#[3795459,306516,2247707,429324,529860,713998,
      0,4690891,4315418,0,0,1212628,
      0,0,205292,0,0,4711371,
      0,0,0,4690891,1105397,4607512,
      0,0,0,0,2461127,3854295])
  z := pathTable(#[1,4714935,3110891,2459163,3122268,3513488,
      0,1,3448171,0,0,2809870,
      0,0,1,0,0,4425860,
      0,0,0,1,4425860,347259,
      0,0,0,0,1,3448171])
  zi := pathTable(#[1,2459163,3126051,4714935,3645385,1628920,
      0,1,2111186,0,0,347259,
      0,0,1,0,0,2216332,
      0,0,0,1,2216332,2809870,
      0,0,0,0,1,2111186])
  d := pathTable(#[1,0,2672898,0,3314297,2097984,
      0,1,0,0,0,2013547,
      0,0,1,0,0,0,
      0,0,0,1,0,3486878,
      0,0,0,0,1,0])
  di := pathTable(#[1,0,3731700,0,1668448,3479847,
      0,1,0,0,0,3486878,
      0,0,1,0,0,0,
      0,0,0,1,0,2013547,
      0,0,0,0,1,0])

private theorem validated : Checked tables := by
  constructor <;> decide +kernel

def at71 := CubicPathTable.action validated
def ry := CubicPathTable.ry validated
def ryi := CubicPathTable.ryi validated
def rr := CubicPathTable.rr validated
def re := CubicPathTable.re validated
def rz := CubicPathTable.rz validated
def rd := CubicPathTable.rd validated
def rdi := CubicPathTable.rdi validated
def fromQ := CubicPathTable.fromQ validated

theorem fromQ_project (w : F) : fromQ (CubicTarget.project w) = at71 w := rfl

open Lean in
run_cmd do
  let axs ← collectAxioms ``fromQ
  unless axs.all ([``propext,``Classical.choice,``Quot.sound].contains ·) do
    throwError m!"Unexpected axiom for fromQ: {axs}"

end AK3.Lift.CubicFrontierAction
