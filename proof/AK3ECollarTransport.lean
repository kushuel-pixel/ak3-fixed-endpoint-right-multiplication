import AK3ECollarEmbed

namespace AK3.ESymbolic.Long
open Verify.AtomicSemantics (Letter Word)
open AK3.Terminal.SPSM.E3Graph

theorem motion_coords {n L d u v w} (W : Walk (BridgeStep n L d) u w v)
    {i j} (eu : u=pos n i) (ev : v=pos n j) :
    if d then j+w.length=i else i+w.length=j := by
  by_cases he : w=[]
  · subst w; cases W
    have e := pos_inj n (eu.symm.trans ev)
    subst j
    simp
  · obtain ⟨a,b,_,_,ea,eb,ht⟩ := bridge_motion W he
    rw [pos_inj n (eu.symm.trans ea),pos_inj n (ev.symm.trans eb)]
    exact ht

theorem uniform_in_collar {f n L d u v w} (hL : Legal f n L) (hn : 8 ≤ n) (s : Bool)
    (W : Walk (BridgeStep n L d) u w v) {i j : ℕ} (eu : u=pos n i) (ev : v=pos n j)
    (li : lo n s ≤ i) (ui : i ≤ hi n s) (lj : lo n s ≤ j) (uj : j ≤ hi n s) :
    (Short.shortGraph f 7 (tape f n L s)).walk (point (offset n s) u) w
      =some (point (offset n s) v) := by
  induction W generalizing i j with
  | nil => rfl
  | cons h ht ih =>
    obtain ⟨k,_,h⟩ := h
    cases d
    · obtain ⟨ek,et,rfl⟩ := h
      have ek' := pos_inj n (eu.symm.trans ek)
      subst i
      have ht' := motion_coords ht et ev
      simp at ht'
      have E := collar_edge hL hn s li (by omega)
      rw [←ek,←et] at E
      simpa [Graph.walk,E] using ih et ev (by omega) (by omega) lj uj
    · obtain ⟨ek,et,rfl⟩ := h
      have ek' := pos_inj n (eu.symm.trans ek)
      subst i
      have ht' := motion_coords ht et ev
      simp at ht'
      have E := (Short.shortGraph f 7 (tape f n L s)).back
        (collar_edge hL hn s (by omega) (by omega) (j:=k))
      rw [←ek,←et] at E
      simpa [Graph.walk,E] using ih et ev (by omega) (by omega) lj uj

theorem bounds_of_near_petal {n i j} (hn : 8 ≤ n) {p : Fin 22}
    (hp : pos n j=.inl p) (hj : j ≤ n) (hi' : i ≤ n) (e₁ : i ≤ j+7) (e₂ : j ≤ i+7) :
    lo n (pside p) ≤ i ∧ i ≤ hi n (pside p) ∧ lo n (pside p) ≤ j ∧ j ≤ hi n (pside p) := by
  rcases coordinate_at_petal hj hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have e : pside 0=false := rfl
    rw [e]
    simp [lo,hi] at *
    omega
  · have e : pside 9=true := rfl
    rw [e]
    simp [lo,hi] at *
    omega

def Supported (n : ℕ) (s : Bool) : V → Prop
  | .inl _ => True
  | .inr i => 0 < i ∧ i < n ∧ lo n s ≤ i ∧ i ≤ hi n s

theorem supported_of_coord {n i} (s : Bool) (hl : lo n s ≤ i) (hu : i ≤ hi n s) (hint : i ≤ n) :
    Supported n s (pos n i) := by
  by_cases h0 : i=0
  · simp [pos,h0,Supported]
  · by_cases he : i=n
    · simp [pos,he,show n≠0 by omega,Supported]
    · simp only [pos,h0,he,ite_false,Supported]
      omega

theorem point_inr_not_petal {n j} (hn : 8 ≤ n) (s : Bool) (p : Fin 22)
    (hj : Supported n s (.inr j)) :
    point (offset n s) (.inr j) ≠ Short.cycleVertex p := by
  obtain ⟨h0,h1,hl,hu⟩ := hj
  have vb : 0 < j-offset n s ∧ j-offset n s < 8 := by
    cases s <;> simp_all [offset,lo,hi] <;> omega
  intro he
  have e := congrArg Fin.val he
  have hmode := Nat.mod_eq_of_lt (a:=21+(j-offset n s)) (b:=29) (by omega)
  have pp : (Short.cycleVertex p).val = p.val := Nat.mod_eq_of_lt (by omega)
  change (Short.pos 7 (j-offset n s)).val=(Short.cycleVertex p).val at e
  rw [pp] at e
  simp [Short.pos,ShortLengthEight,show j-offset n s≠0 by omega,
    show j-offset n s≠8 by omega,Fin.ofNat,hmode] at e
  omega

theorem point_reflects_petal {n u} (hn : 8 ≤ n) (s : Bool) (p : Fin 22)
    (h : Supported n s u) (e : point (offset n s) u=Short.cycleVertex p) :
    u=.inl p := by
  cases u with
  | inl k =>
    congr 1
    apply Fin.ext
    change Short.cycleVertex k=Short.cycleVertex p at e
    simpa [Short.cycleVertex,Fin.ofNat,Nat.mod_eq_of_lt (show k.val < 29 by omega),
      Nat.mod_eq_of_lt (show p.val < 29 by omega)] using congrArg (fun a : Short.Vertex => a.val) e
  | inr j => exact False.elim (point_inr_not_petal hn s p h e)

theorem bridge_segment_in_collar {f n L u v w p}
    (hL : Legal f n L) (hn : 8 ≤ n)
    (W : Walk (AnyBridge n L) u w v) (hr : NoBack w) (hl : w.length ≤ 7)
    (touch : u=.inl p ∨ v=.inl p) :
    Supported n (pside p) u ∧ Supported n (pside p) v ∧
      (Short.shortGraph f 7 (tape f n L (pside p))).walk
        (point (offset n (pside p)) u) w=some (point (offset n (pside p)) v) := by
  by_cases he : w=[]
  · subst w; cases W
    have e := touch.elim id id
    rw [e]
    exact ⟨trivial,trivial,rfl⟩
  · obtain ⟨d,H⟩ := bridge_nonempty_uniform W hr he
    obtain ⟨i,j,hi,hj,ei,ej,move⟩ := bridge_motion H he
    have leh : i ≤ j+7 ∧ j ≤ i+7 := by cases d <;> simp at move <;> omega
    have bounds : lo n (pside p) ≤ i ∧ i ≤ Long.hi n (pside p) ∧
        lo n (pside p) ≤ j ∧ j ≤ Long.hi n (pside p) := by
      rcases touch with z | z
      · obtain ⟨a,b,c,d⟩ := bounds_of_near_petal hn (ei.symm.trans z) hi hj leh.2 leh.1
        exact ⟨c,d,a,b⟩
      · exact bounds_of_near_petal hn (ej.symm.trans z) hj hi leh.1 leh.2
    obtain ⟨li,ui,lj,uj⟩ := bounds
    exact ⟨ei ▸ supported_of_coord _ li ui hi,ej ▸ supported_of_coord _ lj uj hj,
      uniform_in_collar hL hn _ H ei ej li ui lj uj⟩

open Lean in
run_cmd do
  for d in [``uniform_in_collar,``point_reflects_petal,``bridge_segment_in_collar] do
    unless (← Lean.collectAxioms d).all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {d}"
end AK3.ESymbolic.Long
