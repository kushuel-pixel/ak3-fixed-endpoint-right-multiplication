import MoveForcingTerminal
open AK3.SSeven Verify.AtomicSemantics
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
example (ms : List Move) : wordRun ms (fWord, rWord) = inputPair ↔
    groupRun ms (evalState (fWord, rWord)) = evalState inputPair := by
  constructor
  · intro h
    rw [← eval_wordRun, h]
  · intro h
    have hs : ReducedState (fWord, rWord) := by
      constructor <;> apply FreeGroup.isReduced_iff_reduce_eq.mpr <;> decide +kernel
    rw [wordRun_canonical ms _ hs, h]
    simp only [inputPair, evalState, FreeGroup.toWord_mk]
    change (FreeGroup.reduce aWord, FreeGroup.reduce bWord) = (aWord,bWord)
    decide +kernel
