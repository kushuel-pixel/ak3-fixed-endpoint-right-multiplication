import AK3SSevenBoundaries
namespace AK3.SSeven
open Verify.AtomicSemantics
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

def reverse0 : List Move := [.m0,.m0,.m3,.m0,.m1]
def forward0 : List Move := [.m1,.m0,.m2,.m0,.m0]
theorem reverse_exact0 : wordRun reverse0 targetPair=cut5 := by decide +kernel
theorem forward_exact0 : wordRun forward0 cut5=targetPair := by decide +kernel

def reverse1 : List Move := [.m4,.m3,.m2,.m4,.m11]
def forward1 : List Move := [.m10,.m5,.m3,.m2,.m5]
theorem reverse_exact1 : wordRun reverse1 cut5=cut10 := by decide +kernel
theorem forward_exact1 : wordRun forward1 cut10=cut5 := by decide +kernel

def reverse2 : List Move := [.m12,.m10,.m11,.m12,.m10]
def forward2 : List Move := [.m11,.m13,.m10,.m11,.m13]
theorem reverse_exact2 : wordRun reverse2 cut10=cut15 := by decide +kernel
theorem forward_exact2 : wordRun forward2 cut15=cut10 := by decide +kernel

open Lean in
run_cmd do
  for n in [``reverse_exact0,``forward_exact0,``reverse_exact1,``forward_exact1,``reverse_exact2,``forward_exact2] do
    unless (← Lean.collectAxioms n).all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {n}"
end AK3.SSeven
