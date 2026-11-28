import AK3SSevenCurvCalCore

namespace AK3.SSeven.Curvature

theorem scanRay_sound (t v : RayTape) (n k : Nat) (w : Option Int) (M : Int)
    (H : scanRay t v n k w = (true,some M)) :
    (∀ z, w=some z → z≤M) ∧
    ∃ j : Nat, k ≤ j ∧ j < k+n ∧ TapePairAt t v j=false ∧
      (∀ i : Nat, k ≤ i → i < j → TapePairAt t v i=true) ∧
      (∀ i : Nat, k ≤ i → i ≤ j → ∃ z, tapeWeight t v i=some z ∧ z≤M) := by
  induction n generalizing k w with
  | zero => simp [scanRay] at H
  | succ n ih =>
    cases P : tapeWeight t v k with
    | none => simp [scanRay,P] at H
    | some z =>
      cases B : TapePairAt t v k with
      | false =>
        have E : max (w.getD z) z=M := by simpa [scanRay,P,B] using H
        have Z : z≤M := E ▸ le_max_right _ _
        refine ⟨?_,k,le_rfl,by omega,B,?_,?_⟩
        · intro s hs
          have : w.getD z≤M := E ▸ le_max_left _ _
          simpa [hs] using this
        · omega
        · intro i lo hi
          have : i=k := by omega
          subst i
          exact ⟨z,P,Z⟩
      | true =>
        obtain ⟨L,j,A,C,F,G,J⟩ := ih (k+1) (some (max (w.getD z) z))
          (by simpa [scanRay,P,B] using H)
        have E : max (w.getD z) z≤M := L _ rfl
        refine ⟨?_,j,by omega,by omega,F,?_,?_⟩
        · intro s hs
          have : w.getD z≤M := (le_max_left _ _).trans E
          simpa [hs] using this
        · intro i lo hi
          by_cases q : i=k
          · simpa [q] using B
          · exact G i (by omega) hi
        · intro i lo hi
          by_cases q : i=k
          · subst i
            exact ⟨z,P,(le_max_right _ _).trans E⟩
          · exact J i (by omega) hi

theorem ray_scan_spec (a b : Corner) (M : Int)
    (H : tapeScan (makeRayTape a) (makeRayTape (reverseRay b)) = (true,some M)) :
    a≠reverseRay b ∧ fullTurn a b=false ∧
    (∀ k∈lengths a b, ∃ w, weightAt a b k=some w ∧ w≤M) := by
  by_cases E : a=reverseRay b
  · simp [tapeScan,makeRayTape,E] at H
  · have H' : scanRay (makeRayTape a) (makeRayTape (reverseRay b))
        (min (faceSize a) (faceSize (reverseRay b))-1) 1 none = (true,some M) := by
      simpa [tapeScan,makeRayTape,E] using H
    obtain ⟨_, j, lj, hj, f, _, W⟩ :=
      scanRay_sound _ _ _ _ _ _ H'
    change j < 1 + (min (faceSize a) (faceSize b)-1) at hj
    have hj' : j < min (faceSize a) (faceSize b) := by omega
    have jf : cancelsAt a b j=false := (turnTape_eq a b j hj') ▸ f
    have jm : j∈List.range' 1 (min (faceSize a) (faceSize b)-1) := by
      exact List.mem_range'.mpr ⟨j-1,by omega,by omega⟩
    refine ⟨E, ?_, ?_⟩
    · cases X : fullTurn a b
      · rfl
      · have X' := List.all_eq_true.mp X j jm
        simp [jf] at X'
    · intro k hk
      simp only [lengths,ite_eq_right E,List.mem_filter,List.mem_range'] at hk
      obtain ⟨u,hu,eu⟩ := hk.1
      have lk : 1≤k := by omega
      have hk' : k<min (faceSize a) (faceSize b) := by omega
      have kj : k≤j := by
        by_contra hn
        have jmem : j∈List.range' 1 (k-1) := by exact List.mem_range'.mpr ⟨j-1,by omega,by omega⟩
        have truth := List.all_eq_true.mp hk.2 j jmem
        simp [jf] at truth
      obtain ⟨w,hw,le⟩ := W k lk kj
      exact ⟨w,(weightTape_eq a b k hk') ▸ hw,le⟩

end AK3.SSeven.Curvature
