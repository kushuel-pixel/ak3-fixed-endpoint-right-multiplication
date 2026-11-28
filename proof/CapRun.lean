import CapStep

namespace AK3.SSeven.FreeCap.CapSchedule
open Equiv Switch SewnCount
variable {D : Type} [DecidableEq D] [Finite D]

def inverse (a b : Letter) : Prop := b=(a.1,!a.2)

def used (trace : List (D×D)) : List D := trace.flatMap (fun e => [e.1,e.2])

inductive Safe (label : D → Letter) : Perm D → Perm D → List (D×D) → Prop
  | done (p) : Safe label p p []
  | attach {p q : Perm D} {a b : D} {xs : List (D×D)} :
      a≠b → p.SameCycle a b → inverse (label a) (label b) →
      Safe label (twist p a b) q xs → Safe label p q ((a,b)::xs)

theorem Safe.count {label : D → Letter} {p q : Perm D} {xs : List (D×D)}
    (r : Safe label p q xs) :
    Nat.card (Orbits q) = Nat.card (Orbits p)+xs.length := by
  induction r with
  | done => simp
  | attach ne face _ _ ih =>
    rw [ih,card_split ne face,List.length_cons]
    omega

theorem lift_step {label : D → Letter} (s : Layout D) {w : Word}
    (st : FreeGroup.Red.Step ((alive s.boundary).map label) w) :
    ∃ (a b : D) (r : Layout D), a≠b ∧ s.current.SameCycle a b ∧
      inverse (label a) (label b) ∧ r.current=twist s.current a b ∧
      (alive r.boundary).map label=w ∧ (alive r.boundary).length+2=(alive s.boundary).length ∧
      (a::b::alive r.boundary).Perm (alive s.boundary) := by
  generalize eq : (alive s.boundary).map label = t at st
  cases st with
  | @not pre tail x k =>
    obtain ⟨p,q,sum,ep,eq⟩ := List.map_eq_append_iff.mp eq
    cases q with
    | nil => simp at eq
    | cons a q =>
      cases q with
      | nil => simp at eq
      | cons b q =>
        have e : label a=(x,k) ∧ label b=(x,!k) ∧ q.map label=tail := by
          simpa only [List.map_cons,List.cons.injEq] using eq
        obtain ⟨ne,same,r,alive,perm⟩ := s.remove_adjacent p q a b sum
        refine ⟨a,b,r,ne,same,?_,perm,?_,?_,?_⟩
        · simp [inverse,e.1,e.2.1]
        · rw [alive,List.map_append,ep,e.2.2]
        · rw [alive,sum]; simp; omega
        · rw [alive,sum]
          exact (List.perm_middle.trans (List.perm_middle.cons a)).symm

theorem run_from_reduction {label : D → Letter} {w : Word}
    (r : FreeGroup.Red w []) :
    ∀ (s : Layout D), (alive s.boundary).map label=w →
      ∃ (q : Perm D) (trace : List (D×D)), Safe label s.current q trace ∧
        2*trace.length=(alive s.boundary).length ∧ (used trace).Perm (alive s.boundary) := by
  induction r using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro s ee
    have k : alive s.boundary = [] := List.map_eq_nil_iff.mp ee
    exact ⟨s.current,[],.done _,by simp [k],by simp [k,used]⟩
  | head st _ ih =>
    intro s ee
    obtain ⟨a,b,s',ne,face,inv,perm,L,len,mem⟩ := lift_step s (ee.symm ▸ st)
    obtain ⟨q,trace,r,k,u⟩ := ih s' L
    rw [perm] at r
    refine ⟨q,(a,b)::trace,.attach ne face inv r,by simp; omega,?_⟩
    exact ((u.cons b).cons a).trans mem

def initial (l : List D) (nd : l.Nodup) : Layout D where
  boundary := l.map (fun d => (d,true))
  closed := 1
  distinct := by simpa [ports,List.map_map,Function.comp_def] using nd
  closedFixed := by simp

omit [Finite D] in
theorem initial_alive (l : List D) (nd : l.Nodup) : alive (initial l nd).boundary=l := by
  simp [alive,initial,List.filterMap_map]

omit [Finite D] in
theorem initial_current (l : List D) (nd : l.Nodup) : (initial l nd).current=l.formPerm := by
  simp [Layout.current,initial,ports,List.map_map,Function.comp_def]

theorem safe_from_literal {label : D → Letter} (ports : List D) (nd : ports.Nodup)
    (h : FreeGroup.Red (ports.map label) []) :
    ∃ (p : Perm D) (trace : List (D×D)), Safe label ports.formPerm p trace ∧
      2*trace.length=ports.length ∧ (used trace).Perm ports ∧
      Nat.card (Orbits p)=Nat.card (Orbits ports.formPerm)+trace.length := by
  have e : (alive (initial ports nd).boundary).map label=ports.map label := by
    rw [initial_alive]
  obtain ⟨p,trace,s,count,each⟩ := run_from_reduction h (initial ports nd) e
  rw [initial_current] at s
  rw [initial_alive] at count each
  exact ⟨p,trace,s,count,each,s.count⟩

#print axioms Safe.count
#print axioms run_from_reduction
#print axioms safe_from_literal
end AK3.SSeven.FreeCap.CapSchedule
