import AK3ECollarDecompose

namespace AK3.ESymbolic.Long
open Verify.AtomicSemantics (Letter Word)
open AK3.Terminal.SPSM.E3Graph
open AK3.EUniqueBridge.Fixture (x X y Y)

def pside (s : Fin 22) : Bool := decide (9≤s.val)

def point (o : ℕ) : V→Short.Vertex
  | .inl s => Short.cycleVertex s
  | .inr j => Short.pos 7 (j-o)

def lo (n : ℕ) (side : Bool) := if side then n-7 else 0
def hi (n : ℕ) (side : Bool) := if side then n else 7
def offset (n : ℕ) (side : Bool) := if side then n-8 else 0

def fill (f : Short.Family) : Letter := if f=1 then Y else x

def tape (f : Short.Family) (n : ℕ) (L : ℕ→Letter) (side : Bool) (j : ℕ) :=
  if (if side then j=0 else 7≤j) then fill f else L (offset n side+j)

theorem ShortLengthEight : Short.length (7 : Short.LengthIndex)=8 := rfl

theorem fill_allowed : ∀ (f : Short.Family) (i : Fin 8),
    fill f ∈ Short.allowed f 7 i.val := by decide +kernel

theorem inside_allowed : ∀ (f : Short.Family) (i : Fin 8), (0 < i.val) → (i.val < 7) →
    ∀ a : Letter, a∈Short.alphabet f → a∈Short.allowed f 7 i.val := by decide +kernel

theorem ends_allowed : ∀ (f : Short.Family) (i : Fin 8), i.val=0 ∨ i.val=7 →
    ∀ a : Letter, a∈Short.alphabet f → (f=0 → a=x) → (f=1 → a=Y) →
    a∈Short.allowed f 7 i.val := by decide +kernel

theorem legal_tape {f n L} (hL : Legal f n L) (hn : 8≤n) (side : Bool) :
    Short.LegalTape f 7 (tape f n L side) := by
  intro j hj
  rw [ShortLengthEight] at hj
  let i : Fin 8 := ⟨j,hj⟩
  cases side
  · by_cases h7 : 7≤j
    · simpa [tape,h7] using fill_allowed f i
    · by_cases h0 : j=0
      · subst j
        exact ends_allowed f 0 (Or.inl rfl) _ (hL.1 0 (by omega))
          (fun h => (hL.2.1 h).1) (fun h => (hL.2.2 h).1)
      · simpa [tape,offset,h7] using inside_allowed f i (by dsimp [i]; omega)
          (by dsimp [i]; omega) _ (hL.1 j (by omega))
  · by_cases h0 : j=0
    · simpa [i,tape,h0] using fill_allowed f i
    · by_cases h7 : j=7
      · subst j
        have he : n-8+7=n-1 := by omega
        simpa [tape,offset,he] using ends_allowed f 7 (Or.inr rfl) _
          (hL.1 (n-1) (by omega)) (fun h => (hL.2.1 h).2) (fun h => (hL.2.2 h).2)
      · simpa [tape,offset,h0] using inside_allowed f i (by dsimp [i]; omega)
          (by dsimp [i]; omega) _ (hL.1 (n-8+j) (by omega))

theorem left_root_coord : Short.cycleVertex 0=Short.pos 7 0 := rfl
theorem right_root_coord : Short.cycleVertex 9=Short.pos 7 8 := rfl

theorem point_coord {n j : ℕ} (hn : 8≤n) (s : Bool)
    (ha : lo n s≤j) (hb : j≤hi n s) :
    point (offset n s) (pos n j)=Short.pos 7 (j-offset n s) := by
  cases s
  · by_cases h0 : j=0
    · subst j
      exact left_root_coord
    · have hn' : j≠n := by simp [hi] at hb; omega
      simp [pos,h0,hn',point,offset]
  · have h0 : j≠0 := by simp [lo] at ha; omega
    by_cases en : j=n
    · subst j
      have h : n-(n-8)=8 := by omega
      simpa [pos,h0,point,offset,h] using right_root_coord
    · simp [pos,h0,en,point]

theorem tape_coord {f n L j} (hn : 8≤n) (s : Bool)
    (ha : lo n s≤j) (hb : j<hi n s) :
    tape f n L s (j-offset n s)=L j := by
  cases s
  · simp [hi] at hb
    simp [tape,offset,show ¬ 7≤j by omega]
  · simp [lo] at ha
    have he : n-8 + (j-(n-8))=j := by omega
    simp [tape,offset,show j-(n-8)≠0 by omega,he]

theorem collar_edge {f n L j} (hL : Legal f n L) (hn : 8≤n) (s : Bool)
    (ha : lo n s≤j) (hb : j<hi n s) :
    (Short.shortGraph f 7 (tape f n L s)).edge
      (point (offset n s) (pos n j)) (L j)
      =some (point (offset n s) (pos n (j+1))) := by
  have h0 := point_coord hn s ha (Nat.le_of_lt hb)
  have h1 := point_coord hn s (j:=j+1) (by omega) (by omega)
  have hj : offset n s≤j := by cases s <;> simp_all [offset,lo]; omega
  have hi' : j-offset n s<Short.length (7 : Short.LengthIndex) := by
    rw [ShortLengthEight]
    cases s <;> simp_all [offset,hi] <;> omega
  have eq : j+1-offset n s=(j-offset n s)+1 := by omega
  rw [h0,h1,eq,← tape_coord (f:=f) (L:=L) hn s ha hb]
  exact Short.short_actual_bridge_edge f 7 _ (legal_tape hL hn s) _ hi'

theorem petal_side_check : ∀ u a v, petal u a=some v → pside u=pside v := by decide +kernel

theorem petal_short_check : ∀ f u a v, petal u a=some v →
    Short.slot f 7 (Short.cycleVertex u) a=some (Short.cycleVertex v,none) := by decide +kernel

theorem petal_edge_map (f : Short.Family) (T : ℕ→Letter) (o : ℕ)
    {u a v} (h : PetalStep u a v) :
    (Short.shortGraph f 7 T).edge (point o u) a=some (point o v) := by
  obtain ⟨p,q,rfl,rfl,h⟩ := h
  change concreteSlot (Short.slot f 7) T (Short.cycleVertex p) a
    =some (Short.cycleVertex q)
  simp [concreteSlot,petal_short_check f p a q h,matchLabel]

theorem petal_walk_side {p q : V} {w}
    (h : Walk PetalStep p w q) :
    ∀ u v, p=.inl u → q=.inl v → pside u=pside v := by
  induction h with
  | nil => intro u v A B; cases (Sum.inl.inj (A.symm.trans B)); rfl
  | cons hp _ ih =>
    obtain ⟨s,t,rfl,rfl,hp⟩ := hp
    intro u v A B
    cases Sum.inl.inj A
    exact (petal_side_check _ _ _ hp).trans (ih _ _ rfl B)

def petalGraph : Graph (Fin 22) where
  edge := petal
  back h := petal_back _ _ _ h

theorem petal_period_closed : ∀ i sg, petalGraph.walk i (Short.period i sg)=some i := by decide +kernel

theorem long_period_closed {f n L} (hL : Legal f n L) (i : Short.PetalStart) (sg : Bool) :
    (graph hL).walk (.inl i) (Short.period i sg)=some (.inl i) :=
  walk_hom (G:=petalGraph) (H:=graph hL) (f:=Sum.inl)
    (fun h => (chooseEdge_iff hL).mpr (.petal h)) (petal_period_closed i sg)

open Lean in
run_cmd do
  for d in [``legal_tape,``point_coord,``collar_edge,``petal_edge_map,``petal_walk_side,``long_period_closed] do
    unless (← Lean.collectAxioms d).all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {d}"
end AK3.ESymbolic.Long
