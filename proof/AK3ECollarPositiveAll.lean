import AK3ECollarAll
namespace AK3.ESymbolic.Long
open Verify.AtomicSemantics (Letter Word)
open AK3.Terminal.SPSM.E3Graph
open AK3.EUniqueBridge.Fixture (leftWord rightWord)

def shortPoint (m : Short.LengthIndex) : V → Short.Vertex
  | .inl i => Short.cycleVertex i
  | .inr i => Short.pos m i

def petalArcs : List Short.Arc :=
  Short.trace leftWord [0,1,2,3,4,5,6,7,8,0] ++
  Short.trace rightWord [9,10,11,12,13,14,15,16,17,18,19,20,21,9]

def flipArc (p : Short.Arc) : Short.Arc := (p.2.2.1,flip p.2.1,p.1,p.2.2.2)

theorem petal_arc_check : ∀ u a v, petal u a=some v →
    (Short.cycleVertex u,a,Short.cycleVertex v,none) ∈ petalArcs ++ petalArcs.map flipArc :=
  by decide +kernel

theorem all_petal_arcs (f : Short.Family) (m : Short.LengthIndex) (a : Short.Arc)
    (h : a∈petalArcs ++ petalArcs.map flipArc) : a∈Short.arcs f m := by
  unfold Short.arcs
  have inc : ∀ p∈petalArcs, p∈Short.forwardArcs f m :=
    fun p hp => List.mem_append.mpr (Or.inl hp)
  have ha := List.mem_append.mp h
  rcases ha with h | h
  · exact List.mem_append.mpr (Or.inl (inc _ h))
  · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨b,inc b hb,rfl⟩))

theorem short_coord {m i} (hi : i≤Short.length m) :
    shortPoint m (pos (Short.length m) i)=Short.pos m i := by
  by_cases h0 : i=0
  · subst i; rfl
  · by_cases hn : i=Short.length m
    · have h : Short.length m≠0 := by unfold Short.length; omega
      simp [pos,Short.pos,h,hn,shortPoint,Short.cycleVertex]
    · simp [pos,h0,hn,shortPoint]

theorem exact_short_legal {f m L} (hL : Legal f (Short.length m) L) :
    Short.LegalTape f m L := by
  intro i hi
  obtain ⟨hL,hx,hy⟩ := hL
  have h := hL i hi
  by_cases f0 : f=0
  · by_cases he : i=0 ∨ i+1=Short.length m
    · have hh : L i=AK3.EUniqueBridge.Fixture.x := by
        rcases he with rfl | he
        · exact (hx f0).1
        · have e : i=Short.length m-1 := by omega
          rw [e]
          exact (hx f0).2
      simp [Short.allowed,f0,he,hh]
    · simpa [Short.allowed,Short.alphabet,f0,he] using h
  · by_cases f1 : f=1
    · by_cases he : i=0 ∨ i+1=Short.length m
      · have hh : L i=AK3.EUniqueBridge.Fixture.Y := by
          rcases he with rfl | he
          · exact (hy f1).1
          · have e : i=Short.length m-1 := by omega
            rw [e]
            exact (hy f1).2
        simp [Short.allowed,f1,he,hh]
      · simpa [Short.allowed,Short.alphabet,f0,f1,he] using h
    · simpa [Short.allowed,Short.alphabet,f0,f1] using h

theorem short_hom {f m L} (hL : Legal f (Short.length m) L) :
    Hom (graph hL) (Short.shortGraph f m L) (shortPoint m) := by
  intro u v a h
  rcases step_cases ((chooseEdge_iff hL).mp h) with ⟨s,t,rfl,rfl,hp⟩ |
    ⟨i,hi,rfl,rfl,rfl⟩ | ⟨i,hi,rfl,rfl,rfl⟩
  · exact (Short.short_exact_edge f m L _ _ _).mpr
      ⟨none,all_petal_arcs f m _ (petal_arc_check _ _ _ hp),trivial⟩
  · rw [short_coord (by omega),short_coord (by omega)]
    exact Short.short_actual_bridge_edge f m L (exact_short_legal hL) i hi
  · rw [short_coord (by omega),short_coord (by omega)]
    exact (Short.shortGraph f m L).back (Short.short_actual_bridge_edge f m L (exact_short_legal hL) i hi)

def Live (n : ℕ) : V→Prop
  | .inl _ => True
  | .inr i => 0 < i ∧ i < n

theorem live_pos {n j} (_hj : j≤n) : Live n (pos n j) := by
  by_cases h0 : j=0
  · simp [pos,h0,Live]
  · by_cases hn : j=n
    · have nn : n≠0 := by omega
      simp [pos,hn,nn,Live]
    · simp only [pos,h0,hn,ite_false,Live]
      omega

theorem live_step {n L u a v} (h : Step n L u a v) : Live n u := by
  cases h with
  | petal _ => trivial
  | forward _ hi => exact live_pos (by omega)
  | backward _ hi => exact live_pos (by omega)

theorem reflect_short {m u} (i : Short.PetalStart) (hu : Live (Short.length m) u)
    (E : shortPoint m u=Short.cycleVertex i) : u=.inl i := by
  have e := congrArg (fun v : Short.Vertex => v.val) E
  have ei : (Short.cycleVertex i).val=i.val := Nat.mod_eq_of_lt (by omega)
  rw [ei] at e
  cases u with
  | inl k =>
    have ee : (Short.cycleVertex k).val=k.val := Nat.mod_eq_of_lt (by omega)
    change (Short.cycleVertex k).val=i.val at e
    rw [ee] at e
    exact congrArg Sum.inl (Fin.ext e)
  | inr j =>
    obtain ⟨h0,h1⟩ := hu
    change (Short.pos m j).val=i.val at e
    have th : Short.length m≤8 := by unfold Short.length; omega
    simp [Short.pos,show j≠0 by omega,show j≠Short.length m by omega,Fin.ofNat,
      Nat.mod_eq_of_lt (show 21+j<29 by omega)] at e
    omega

theorem short_case {f m L} (hL : Legal f (Short.length m) L)
    (i : Short.PetalStart) (sg : Bool) (u v : V) :
    (graph hL).walk u (Short.period i sg)=some v → u=.inl i ∧ v=.inl i := by
  intro h
  have hs := walk_hom (short_hom hL) h
  obtain ⟨closed,source,_,only⟩ := Short.short_all_periods f m L i sg
  have em := (only _ ⟨_,hs⟩).trans (only _ ⟨_,closed⟩).symm
  have hw := asWalk hL h
  have hl : Live (Short.length m) u := by
    cases ee : Short.period i sg with
    | nil =>
      have := Short.petal_period_all_letters i sg (0,true)
      simp [ee] at this
    | cons a r =>
      rw [ee] at hw
      cases hw with
      | cons first _ => exact live_step first
  obtain rfl := reflect_short i hl em
  rw [long_period_closed hL i sg] at h
  exact ⟨rfl,(Option.some.inj h).symm⟩

theorem graph_eq {f n n' L} (hL : Legal f n L) (hL' : Legal f n' L)
    (e : n=n') : graph hL=graph hL' := by subst n'; rfl

theorem all_positive_periods {f n L} (hL : Legal f n L) (hn : 0<n)
    (i : Short.PetalStart) (sg : Bool) (u v : V) :
    (graph hL).walk u (Short.period i sg)=some v ↔ u=.inl i ∧ v=.inl i := by
  by_cases h8 : 8≤n
  · exact long_all_periods hL h8 i sg u v
  · let m : Short.LengthIndex := ⟨n-1,by omega⟩
    have e : Short.length m=n := by dsimp [m,Short.length]; omega
    have hL' : Legal f (Short.length m) L := e.symm ▸ hL
    rw [graph_eq hL hL' e.symm]
    exact ⟨short_case hL' i sg u v,by rintro ⟨rfl,rfl⟩; exact long_period_closed hL' i sg⟩

open Lean in
run_cmd do
  for d in [``petal_arc_check,``exact_short_legal,``short_hom,``reflect_short,``all_positive_periods] do
    unless (← Lean.collectAxioms d).all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {d}"
end AK3.ESymbolic.Long
