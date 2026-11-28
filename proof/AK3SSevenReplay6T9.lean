import AK3SSevenBoundaries
namespace AK3.SSeven
open Verify.AtomicSemantics
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

def reverse6 : List Move := [.m7,.m8,.m6,.m7,.m8]
def forward6 : List Move := [.m9,.m6,.m7,.m9,.m6]
theorem reverse_exact6 : wordRun reverse6 cut30=cut35 := by decide +kernel
theorem forward_exact6 : wordRun forward6 cut35=cut30 := by decide +kernel

def reverse7 : List Move := [.m6,.m1,.m4,.m1,.m3]
def forward7 : List Move := [.m2,.m1,.m5,.m1,.m7]
theorem reverse_exact7 : wordRun reverse7 cut35=cut40 := by decide +kernel
theorem forward_exact7 : wordRun forward7 cut40=cut35 := by decide +kernel

def reverse8 : List Move := [.m11,.m2,.m7,.m1,.m5]
def forward8 : List Move := [.m4,.m1,.m6,.m3,.m10]
theorem reverse_exact8 : wordRun reverse8 cut40=cut45 := by decide +kernel
theorem forward_exact8 : wordRun forward8 cut45=cut40 := by decide +kernel

open Lean in
run_cmd do
  for n in [``reverse_exact6,``forward_exact6,``reverse_exact7,``forward_exact7,``reverse_exact8,``forward_exact8] do
    unless (← Lean.collectAxioms n).all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {n}"
end AK3.SSeven
