import MarkedIntervals
namespace AK3.SSeven.Curvature
set_option maxRecDepth 8500
set_option maxHeartbeats 5000000

theorem rayStart_same {c : Corner} (n : Nat) (h : ValidPos c) :
    rayStart (reverseRay (advanceCorner c n)) n = rayStart c n := by
  obtain ⟨f,p,b⟩ := c
  fin_cases f <;> cases b <;>
    simp [rayStart,advanceCorner,faceSize,turnPos,relator,relatorRows,reverseRay,ValidPos] at *
  all_goals omega

theorem endpoints_sum {c : Corner} {n : Nat} (pos : ValidPos c)
    {l r : Int} (L : endpoint c n = some l)
    (H : endpoint (reverseRay (advanceCorner c n)) n = some r) :
    l+r=intervalMass c.1 (rayStart c n) n := by
  have e := rayStart_same n pos
  unfold endpoint at L H
  rw [e] at H
  have hsheet : (reverseRay (advanceCorner c n)).1 = c.1 := rfl
  have flag : (reverseRay (advanceCorner c n)).2.2 = !c.2.2 := rfl
  rw [hsheet,flag] at H
  cases R : intervalEnds c.1 (rayStart c n) n with
  | none => simp [R] at L
  | some p =>
    obtain ⟨a,b⟩ := p
    have en := interval_end_sum _ _ _ _ _ R
    cases s : c.2.2 <;> simp [R,s] at L H <;> omega

def MarkedRelativeMap.leftOf {D : Type} {S : DartPerms D} {R : Retains S}
    (M : MarkedRelativeMap S R) (F : FirstReturns R) (d : KeptDart R) : Int :=
  (endpoint (M.read d.val) (F.len d)).getD 0

def MarkedRelativeMap.rightOf {D : Type} {S : DartPerms D} {R : Retains S}
    (M : MarkedRelativeMap S R) (F : FirstReturns R) (d : KeptDart R) : Int :=
  (endpoint (reverseRay (M.read (F.next d).val)) (F.len d)).getD 0

theorem MarkedRelativeMap.vertex_weight_eq {D : Type} {S : DartPerms D} {R : Retains S}
    (M : MarkedRelativeMap S R) (F : FirstReturns R) (d : KeptDart R) :
    weightAt (M.read d.val) (M.read (S.vertex d.val)) (F.len d) =
      some (M.leftOf F d + M.rightOf F (F.reverse d)) := by
  obtain ⟨_,w,W,_⟩ := M.certified_interval (F.interval d)
  obtain ⟨l,r,L,H,e⟩ := ray_positions_sound _ _ _ _ W
  unfold MarkedRelativeMap.leftOf MarkedRelativeMap.rightOf
  rw [F.next_reverse,F.reverse_length,L,H]
  simp only [Option.getD_some]
  exact W.trans (congrArg some e)

theorem MarkedRelativeMap.interval_mass_side {D : Type} {S : DartPerms D} {R : Retains S}
    (M : MarkedRelativeMap S R) (F : FirstReturns R) (d : KeptDart R) :
    M.leftOf F d + M.rightOf F d =
      intervalMass (M.read d.val).1 (rayStart (M.read d.val) (F.len d)) (F.len d) := by
  obtain ⟨_,w,W,_⟩ := M.certified_interval (F.interval d)
  obtain ⟨l,_,L,_,_⟩ := ray_positions_sound _ _ _ _ W
  obtain ⟨_,w',W',_⟩ := M.certified_interval (F.interval (F.reverse d))
  obtain ⟨_,r,_,H,_⟩ := ray_positions_sound _ _ _ _ W'
  have E : S.vertex (F.reverse d).val = (F.next d).val := by
    rw [← F.next_reverse,F.reverse_invol]
  rw [E,F.reverse_length] at H
  have z : M.read (F.next d).val = advanceCorner (M.read d.val) (F.len d) :=
    M.forward_read d.val (F.len d)
  unfold MarkedRelativeMap.leftOf MarkedRelativeMap.rightOf
  rw [L,H]
  simp only [Option.getD_some]
  rw [z] at H
  exact endpoints_sum (M.support d.val) L H

/-- Each chart is extracted from the uncompressed readings and the actual
first returns. A cyclic enumeration of the retained vertex is the only
incidence input; overlapping interval, support, and weight fields are derived. -/
def MarkedRelativeMap.vertexChart {D : Type} {S : DartPerms D} {R : Retains S}
    (M : MarkedRelativeMap S R) (F : FirstReturns R) {n : Nat}
    (d : Fin n → KeptDart R) (f : Fin 2)
    (same : ∀ i, M.vertex_factor (d i).val = f)
    (cyclic : ∀ i, (d (rayNext i)).val = S.vertex (d i).val) :
    VertexChart f n where
  read i := M.read (d i).val
  length i := F.len (d i)
  weight i := M.leftOf F (d i) + M.rightOf F (F.reverse (d i))
  supported i := M.support (d i).val
  same_factor i := (M.factor_at (d i).val).trans (congrArg some (same i))
  interior_and_separation i := by
    rw [cyclic]
    exact M.interval_candidate (F.interval (d i))
  weighted i := by
    rw [cyclic]
    exact M.vertex_weight_eq F (d i)

#print axioms endpoints_sum
#print axioms MarkedRelativeMap.interval_mass_side
#print axioms MarkedRelativeMap.vertexChart
end AK3.SSeven.Curvature
