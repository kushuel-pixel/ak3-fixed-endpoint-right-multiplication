import FreeCap

namespace AK3.SSeven.FreeCap

abbrev Stamp := Nat × Letter
abbrev Pairing := Stamp × Stamp
def before (a b : Stamp) : Prop := a.1 < b.1
def inside (p : Pairing) (a : Stamp) : Prop := p.1.1 < a.1 ∧ a.1 < p.2.1
def crosses (p q : Pairing) : Prop :=
  (p.1.1 < q.1.1 ∧ q.1.1 < p.2.1 ∧ p.2.1 < q.2.1) ∨
  (q.1.1 < p.1.1 ∧ p.1.1 < q.2.1 ∧ q.2.1 < p.2.1)
def inversePair (p : Pairing) : Prop :=
  p.1.2.1 = p.2.2.1 ∧ p.2.2.2 = !p.1.2.2
def ports (ps : List Pairing) : List Stamp :=
  ps.flatMap fun p => [p.1,p.2]

def stamp (n : Nat) : Word → List Stamp
  | [] => []
  | a::w => (n,a) :: stamp (n+1) w

theorem stamp_letters (n : Nat) (w : Word) : (stamp n w).map Prod.snd = w := by
  induction w generalizing n with
  | nil => rfl
  | cons a w ih => simp [stamp,ih]

theorem stamp_lower (n : Nat) (w : Word) (a : Stamp) (h : a ∈ stamp n w) :
    n ≤ a.1 := by
  induction w generalizing n with
  | nil => simp [stamp] at h
  | cons b w ih =>
    simp only [stamp,List.mem_cons] at h
    rcases h with rfl | h
    · exact Nat.le_refl _
    · exact Nat.le_trans (Nat.le_succ n) (ih (n+1) h)

theorem stamp_sorted (n : Nat) (w : Word) : (stamp n w).Pairwise before := by
  induction w generalizing n with
  | nil => exact .nil
  | cons a w ih =>
    apply List.Pairwise.cons _ (ih (n+1))
    intro b h
    exact stamp_lower (n+1) w b h

structure Cap (src live : List Stamp) (ps : List Pairing) : Prop where
  coverage : (live ++ ports ps).Perm src
  sorted : live.Pairwise before
  ordered : ∀ p ∈ ps, before p.1 p.2
  inverse : ∀ p ∈ ps, inversePair p
  planar : ps.Pairwise (fun p q => ¬ crosses p q)
  clear : ∀ p ∈ ps, ∀ a ∈ live, ¬ inside p a

theorem initial_cap (src : List Stamp) (h : src.Pairwise before) :
    Cap src src [] := by
  constructor
  · simp [ports]
  · exact h
  · simp
  · simp
  · exact .nil
  · simp

theorem add_pair {src pre tail : List Stamp} {ps : List Pairing} {a b : Stamp}
    (h : Cap src (pre ++ a::b::tail) ps) (ab : inversePair (a,b)) :
    Cap src (pre ++ tail) ((a,b)::ps) := by
  have order := List.pairwise_append.mp h.sorted
  have orderTail := List.pairwise_cons.mp order.2.1
  have orderTail' := List.pairwise_cons.mp orderTail.2
  have lt : before a b := orderTail.1 b (by simp)
  constructor
  · have p : (pre ++ tail ++ [a,b] ++ ports ps).Perm
        (pre ++ a::b::(tail ++ ports ps)) := by
      have s : (tail ++ [a,b]).Perm ([a,b] ++ tail) := List.perm_append_comm
      simpa [List.append_assoc] using (s.append_right (ports ps)).append_left pre
    simpa [ports,List.append_assoc] using p.trans (by
      simpa [List.append_assoc] using h.coverage)
  · exact List.pairwise_append.mpr ⟨order.1,orderTail'.2,fun x hx y hy =>
      order.2.2 x hx y (by simp [hy])⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact lt
    · exact h.ordered p hp
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ab
    · exact h.inverse p hp
  · refine List.Pairwise.cons ?_ h.planar
    intro q hq cross
    rcases cross with ⟨_,hb,hc⟩ | ⟨ha,hb,_⟩
    · exact h.clear q hq b (by simp) ⟨hb,hc⟩
    · exact h.clear q hq a (by simp) ⟨ha,hb⟩
  · intro p hp x hx xx
    rcases List.mem_cons.mp hp with rfl | hp
    · rcases List.mem_append.mp hx with hx | hx
      · have le := order.2.2 x hx a (by simp)
        exact Nat.lt_asymm le xx.1
      · have le := orderTail'.1 x hx
        exact Nat.lt_asymm le xx.2
    · exact h.clear p hp x (List.mem_append.mpr ((List.mem_append.mp hx).imp id (by
        intro m
        simp [m]))) xx

theorem lift_step {src live : List Stamp} {ps : List Pairing} {w : Word}
    (h : Cap src live ps) (r : FreeGroup.Red.Step (live.map Prod.snd) w) :
    ∃ next qs, next.map Prod.snd = w ∧ Cap src next qs := by
  generalize e : live.map Prod.snd = u at r
  cases r with
  | @not pre tail x b =>
    obtain ⟨p,q,sum,ep,eq⟩ := List.map_eq_append_iff.mp e
    subst live
    cases q with
    | nil => simp at eq
    | cons a q =>
      cases q with
      | nil => simp at eq
      | cons d q =>
        have eparts : a.2 = (x,b) ∧ d.2 = (x,!b) ∧ q.map Prod.snd = tail := by
          simpa only [List.map_cons,List.cons.injEq] using eq
        obtain ⟨ea,ed,et⟩ := eparts
        refine ⟨p++q,(a,d)::ps,by simp [ep,et],add_pair h ?_⟩
        simp [inversePair,ea,ed]

theorem extend_cap {src : List Stamp} {u w : Word} (r : FreeGroup.Red u w) :
    ∀ live ps, live.map Prod.snd = u → Cap src live ps →
    ∃ next qs, next.map Prod.snd = w ∧ Cap src next qs := by
  induction r with
  | refl => intro live ps e h; exact ⟨live,ps,e,h⟩
  | tail _ s ih =>
    intro live ps e h
    obtain ⟨mid,qs,em,hm⟩ := ih live ps e h
    exact lift_step hm (em ▸ s)

theorem stamp_unique (n : Nat) (w : Word) : ((stamp n w).map Prod.fst).Nodup := by
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  exact (stamp_sorted n w).imp (fun h => Nat.ne_of_lt h)

theorem collapse_noncrossing (h : yQ=1) :
    ∃ (ds : List Cell) (a : Stamp) (ps : List Pairing),
      a.2 = c ∧ Cap (stamp 0 (tape ds)) [a] ps ∧
        ((a::ports ps).map Prod.fst).Nodup := by
  obtain ⟨ds,r⟩ := collapse_cap h
  obtain ⟨next,ps,e,cap⟩ := extend_cap r _ [] (stamp_letters 0 _) (initial_cap _ (stamp_sorted 0 _))
  cases next with
  | nil => simp at e
  | cons a rest =>
    cases rest with
    | nil =>
      refine ⟨ds,a,ps,by simpa using e,cap,?_⟩
      exact ((cap.coverage.map Prod.fst).nodup_iff).mpr (stamp_unique 0 _)
    | cons b rest => simp at e

#print axioms add_pair
#print axioms extend_cap
#print axioms collapse_noncrossing
end AK3.SSeven.FreeCap
