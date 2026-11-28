import AK3SSevenCurvHotFour

namespace AK3.SSeven.Curvature

theorem tape_pair_symm (u v : RayTape) (k : Nat) :
    TapePairAt u v k=TapePairAt v u k := by
  unfold TapePairAt
  have Z (a b : Int) : (a-b)%5=0 ↔ (b-a)%5=0 := by omega
  simp only [Z (u.exp[k]?.getD 0) (v.exp[k]?.getD 0)]

theorem tape_weight_symm (u v : RayTape) (k : Nat) :
    tapeWeight u v k=tapeWeight v u k := by
  simp only [tapeWeight]
  cases u.ends[k]?.getD none <;> cases v.ends[k]?.getD none <;> simp [add_comm]

theorem scan_symm (u v : RayTape) (n k : Nat) (z : Option Int) :
    scanRay u v n k z=scanRay v u n k z := by
  induction n generalizing k z with
  | zero => rfl
  | succ n ih =>
    rw [scanRay,scanRay,tape_weight_symm u v k,tape_pair_symm u v k]
    cases tapeWeight v u k <;> simp only [ih]

theorem tapeScan_symm (u v : RayTape) : tapeScan u v=tapeScan v u := by
  unfold tapeScan
  by_cases h : u.corner=v.corner
  · simp [h]
  · have n : v.corner≠u.corner := fun z=>h z.symm
    simp only [ite_eq_right h,ite_eq_right n,min_comm]
    exact scan_symm _ _ _ _ _

theorem flip_invol0 (i : VC) : flipIndex0 (flipIndex0 i)=i := by
  apply Fin.ext
  by_cases P : i.val%2=0
  · have N : (i.val+1)%2≠0 := by omega
    simp [flipIndex0,P,N]
  · have Z : (i.val-1)%2=0 := by omega
    simp only [flipIndex0,ite_eq_right P,Z,ite_true]
    omega

theorem flip_invol1 (i : VC) : flipIndex1 (flipIndex1 i)=i := flip_invol0 i

theorem matrix_reverse0 (i j : VC) :
    matrix0 i j=matrix0 (flipIndex0 j) (flipIndex0 i) := by
  rw [(matrixCheck_sound _ _ _ _ _ _ (pairOK0 i j)).2,
      (matrixCheck_sound _ _ _ _ _ _ (pairOK0 (flipIndex0 j) (flipIndex0 i))).2,
      flip_invol0,tapeScan_symm]

theorem matrix_reverse1 (i j : VC) :
    matrix1 i j=matrix1 (flipIndex1 j) (flipIndex1 i) := by
  rw [(matrixCheck_sound _ _ _ _ _ _ (pairOK1 i j)).2,
      (matrixCheck_sound _ _ _ _ _ _ (pairOK1 (flipIndex1 j) (flipIndex1 i))).2,
      flip_invol1,tapeScan_symm]

def decodeCached (row : Nat) (j : VC) : Option Int :=
  let d := (row >>> (14*j.val)) &&& 16383
  if d=0 then none else some ((d:Int)-8192)

theorem matrix_rowCache0 (i : VC) (bits : Nat) (R : matrixData0[i.val]?.getD 0=bits) :
    matrix0 i=decodeCached bits := by
  funext j
  simp only [matrix0,decodePair,R,decodeCached]

theorem matrix_rowCache1 (i : VC) (bits : Nat) (R : matrixData1[i.val]?.getD 0=bits) :
    matrix1 i=decodeCached bits := by
  funext j
  simp only [matrix1,decodePair,R,decodeCached]

theorem matrix_colCache0 (i : VC) (bits : Nat)
    (R : matrixData0[(flipIndex0 i).val]?.getD 0=bits) :
    (fun j=>matrix0 j i)=fun j=>decodeCached bits (flipIndex0 j) := by
  funext j
  rw [matrix_reverse0 j i, matrix_rowCache0 _ _ R]

theorem matrix_colCache1 (i : VC) (bits : Nat)
    (R : matrixData1[(flipIndex1 i).val]?.getD 0=bits) :
    (fun j=>matrix1 j i)=fun j=>decodeCached bits (flipIndex1 j) := by
  funext j
  rw [matrix_reverse1 j i, matrix_rowCache1 _ _ R]

end AK3.SSeven.Curvature
