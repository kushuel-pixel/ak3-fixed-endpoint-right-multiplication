import CapVertices

namespace AK3.SSeven.FreeCap.Vertex

theorem same_fiber {n k : Nat} {ps : Edges}
    {a b : Corner (n+2)} {x : Corner n}
    (ha : fold k a = some x) (hb : fold k b = some x) :
    (Quot.mk (Link (n+2) (insert k ps)) a) = Quot.mk _ b := by
  obtain ⟨an,ax⟩ := index_of_fold ha
  obtain ⟨bn,bx⟩ := index_of_fold hb
  have pairEq (j l : Corner (n+2)) (hj : j.val=k) (hl : l.val=k+2) :
      (Quot.mk (Link (n+2) (insert k ps)) j) = Quot.mk _ l := by
    exact Quot.sound (.left (k,k+1) (by simp [insert]) _ _ hj hl)
  unfold imageIdx at ax bx
  split at ax <;> split at bx
  · exact congrArg (Quot.mk _) (Fin.ext (by omega))
  · exact pairEq a b (by omega) (by omega)
  · exact (pairEq b a (by omega) (by omega)).symm
  · exact congrArg (Quot.mk _) (Fin.ext (by omega))

theorem lift_compatible {n k : Nat} {ps : Edges} (hk : k≤n) (hp : Valid n ps)
    {a b : Corner n} (h : Link n ps a b) :
    (Quot.mk (Link (n+2) (insert k ps)) (pick k a)) = Quot.mk _ (pick k b) := by
  have glue {x y : Corner (n+2)} (hx : fold k x = some a) (hy : fold k y = some b)
      (l : Link (n+2) (insert k ps) x y) :
      (Quot.mk (Link (n+2) (insert k ps)) (pick k a)) = Quot.mk _ (pick k b) :=
    (same_fiber (fold_pick k a) hx).trans
      ((Quot.sound l).trans (same_fiber hy (fold_pick k b)))
  cases h with
  | seam _ _ ha hb =>
    apply glue (x := ⟨0,by omega⟩) (y := ⟨n+2,by omega⟩)
    · have h' := fold_zero (n:=n) (k:=k) (a:=⟨0,by omega⟩) rfl
      exact h'.trans (congrArg some (Fin.ext ha.symm))
    · have h' := fold_last (n:=n) (k:=k) (a:=⟨n+2,by omega⟩) hk rfl
      exact h'.trans (congrArg some (Fin.ext hb.symm))
    · exact .seam _ _ rfl rfl
  | left p m _ _ ha hb =>
    have hq := hp p m
    have s1 : shift k p.1 < n+2 := by unfold shift; split <;> omega
    have s2 : shift k p.2 < n+2 := by unfold shift; split <;> omega
    apply glue (x := ⟨shift k p.1,by omega⟩) (y := ⟨shift k p.2+1,by omega⟩)
    · exact (fold_at_shift (k:=k) (i:=p.1) (by omega) rfl).trans
        (congrArg some (Fin.ext ha.symm))
    · exact (fold_after_shift (k:=k) (i:=p.2) hq.2 rfl).trans
        (congrArg some (Fin.ext hb.symm))
    · exact .left (shift k p.1,shift k p.2)
        (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p,m,rfl⟩)) _ _ rfl rfl
  | right p m _ _ ha hb =>
    have hq := hp p m
    have s1 : shift k p.1 < n+2 := by unfold shift; split <;> omega
    have s2 : shift k p.2 < n+2 := by unfold shift; split <;> omega
    apply glue (x := ⟨shift k p.1+1,by omega⟩) (y := ⟨shift k p.2,by omega⟩)
    · exact (fold_after_shift (k:=k) (i:=p.1) (by omega) rfl).trans
        (congrArg some (Fin.ext ha.symm))
    · exact (fold_at_shift (k:=k) (i:=p.2) (by omega) rfl).trans
        (congrArg some (Fin.ext hb.symm))
    · exact .right (shift k p.1,shift k p.2)
        (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p,m,rfl⟩)) _ _ rfl rfl

def ascend {n k : Nat} {ps : Edges} (hk : k≤n) (hp : Valid n ps) :
    Option (Vertices n ps) → Vertices (n+2) (insert k ps)
  | none => Quot.mk _ (middle hk)
  | some q => Quot.lift (fun a => Quot.mk _ (pick k a))
      (fun _ _ => lift_compatible hk hp) q

/-- Gluing back an adjacent, mutually paired pair of sides adds a single
isolated corner-class and retains every other old corner-class. -/
def vertexEquiv {n k : Nat} {ps : Edges} (hk : k≤n) (hp : Valid n ps) :
    Vertices (n+2) (insert k ps) ≃ Option (Vertices n ps) where
  toFun := descend hk hp
  invFun := ascend hk hp
  left_inv := by
    intro q
    induction q using Quot.ind with
    | _ a =>
      change ascend hk hp ((fold k a).map (Quot.mk (Link n ps))) = Quot.mk _ a
      cases h : fold k a with
      | none =>
        apply congrArg (Quot.mk _)
        exact Fin.ext ((fold_none hk h).symm)
      | some b =>
        exact same_fiber (fold_pick k b) h
  right_inv := by
    intro q
    cases q with
    | none =>
      change (fold k (middle hk)).map (Quot.mk (Link n ps)) = none
      rw [fold_middle hk]; rfl
    | some q =>
      induction q using Quot.ind with
      | _ a =>
        change (fold k (pick k a)).map (Quot.mk (Link n ps)) = some (Quot.mk _ a)
        rw [fold_pick]; rfl

#print axioms same_fiber
#print axioms vertexEquiv
end AK3.SSeven.FreeCap.Vertex
