import AK3SSevenCurvDartSphere
namespace AK3.SSeven.Curvature
set_option maxHeartbeats 5000000
set_option maxRecDepth 8500

def advanceCorner (c : Corner) (k : Nat) : Corner := (c.1,turnPos c k,c.2.2)

def ValidPos (c : Corner) : Prop := c.2.1 < faceSize c

theorem face_pos (c : Corner) : 0 < faceSize c := by
  have q (f : Sheet) : 0 < (relator f).length := by fin_cases f <;> decide +kernel
  exact q c.1

theorem advance_zero {c : Corner} (h : ValidPos c) : advanceCorner c 0 = c := by
  obtain ⟨f,p,b⟩ := c
  have z : p < faceSize (f,p,b) := h
  have h' : p % faceSize (f,p,b) = p := Nat.mod_eq_of_lt z
  cases b <;> simp [advanceCorner,turnPos,faceSize] at *
  · exact Nat.mod_eq_of_lt h
  · exact Nat.mod_eq_of_lt h

theorem advance_succ (c : Corner) (k : Nat) :
    advanceCorner (advanceCorner c k) 1 = advanceCorner c (k+1) := by
  obtain ⟨f,p,b⟩ := c
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · fin_cases f <;> cases b <;> simp [advanceCorner,turnPos,faceSize,relator,relatorRows] <;> omega
    · rfl

theorem advance_reverse_one {c : Corner} (h : ValidPos c) :
    advanceCorner (reverseRay (advanceCorner c 1)) 1 = reverseRay c := by
  obtain ⟨f,p,b⟩ := c
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · fin_cases f <;> cases b <;> simp [advanceCorner,turnPos,faceSize,relator,relatorRows,reverseRay,ValidPos] at * <;> omega
    · rfl

theorem turnPower_zero_advance {c : Corner} (k : Nat) :
    turnPower (advanceCorner c k) 0 = turnPower c k := by
  have hb : ValidPos (advanceCorner c k) := Nat.mod_lt _ (face_pos c)
  have h := congrArg (fun a : Corner => a.2.1) (advance_zero hb)
  change turnPos (advanceCorner c k) 0 = turnPos c k at h
  unfold turnPower
  rw [h]
  rfl

theorem turnPower_zero_reverse (c : Corner) : turnPower (reverseRay c) 0 = -turnPower c 0 := by
  obtain ⟨f,p,b⟩ := c
  cases b <;> simp [turnPower,turnPos,reverseRay,faceSize]

#print axioms advance_succ
#print axioms advance_reverse_one
end AK3.SSeven.Curvature
