import AK3SSevenBoundaries
namespace AK3.SSeven
open Verify.AtomicSemantics
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

def reverse3 : List Move := [.m11,.m12,.m10,.m11,.m12]
def forward3 : List Move := [.m13,.m10,.m11,.m13,.m10]
theorem reverse_exact3 : wordRun reverse3 cut15=cut20 := by decide +kernel
theorem forward_exact3 : wordRun forward3 cut20=cut15 := by decide +kernel

def reverse4 : List Move := [.m10,.m11,.m12,.m10,.m11]
def forward4 : List Move := [.m10,.m11,.m13,.m10,.m11]
theorem reverse_exact4 : wordRun reverse4 cut20=cut25 := by decide +kernel
theorem forward_exact4 : wordRun forward4 cut25=cut20 := by decide +kernel

def reverse5 : List Move := [.m12,.m10,.m7,.m8,.m6]
def forward5 : List Move := [.m7,.m9,.m6,.m11,.m13]
theorem reverse_exact5 : wordRun reverse5 cut25=cut30 := by decide +kernel
theorem forward_exact5 : wordRun forward5 cut30=cut25 := by decide +kernel

open Lean in
run_cmd do
  for n in [``reverse_exact3,``forward_exact3,``reverse_exact4,``forward_exact4,``reverse_exact5,``forward_exact5] do
    unless (← Lean.collectAxioms n).all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {n}"
end AK3.SSeven
