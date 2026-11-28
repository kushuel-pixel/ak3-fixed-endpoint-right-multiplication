import AK3ESymbolicReader

namespace AK3.ESymbolic
open Verify.AtomicSemantics (Letter Word)
open AK3.Terminal.SPSM.E3Graph

def matchLabel (L : ℕ→Letter) : Option Demand → Bool
  | none => true
  | some (i,a) => decide (L i=a)

theorem matchLabel_true (L : ℕ→Letter) (d : Option Demand) :
    matchLabel L d=true ↔ Compatible L d := by
  rcases d with _|⟨i,a⟩ <;> simp [matchLabel,Compatible]

def Symmetric {V : Type} (T : Symbolic V) : Prop :=
  ∀ {s t a d}, T s a=some (t,d) → T t (flip a)=some (s,d)

def concreteSlot {V : Type} (T : Symbolic V) (L : ℕ→Letter) (s : V) (a : Letter) : Option V :=
  ((T s a).filter (fun p => matchLabel L p.2)).map Prod.fst

theorem concreteSlot_iff {V : Type} (T : Symbolic V) (L : ℕ→Letter)
    (s t : V) (a : Letter) :
    concreteSlot T L s a=some t ↔ ∃ d, T s a=some (t,d) ∧ Compatible L d := by
  unfold concreteSlot
  cases e : T s a with
  | none => simp
  | some p =>
    rcases p with ⟨u,d⟩
    cases ed : matchLabel L d <;> simp [ed,←matchLabel_true L]

def specialize {V : Type} (T : Symbolic V) (I : Symmetric T) (L : ℕ→Letter) : Graph V where
  edge := concreteSlot T L
  back {s t a} h := by
    obtain ⟨d,e,hd⟩ := (concreteSlot_iff T L s t a).mp h
    exact (concreteSlot_iff T L t s (flip a)).mpr ⟨d,I e,hd⟩

theorem specialize_refines {V : Type} (T : Symbolic V) (I : Symmetric T) (L : ℕ→Letter) :
    Refines (specialize T I L) T L := by
  intro s t a e
  exact (concreteSlot_iff T L s t a).mp e

theorem register_backwards (L : ℕ→Letter) {S D : Memory} {d : Option Demand}
    (h : register S d=some D) (co : Consistent L D) :
    Consistent L S ∧ Compatible L d := by
  rcases d with _|⟨i,a⟩
  · have e : S=D := Option.some.inj h
    exact ⟨e ▸ co,trivial⟩
  · by_cases hs : (S.all (fun q => decide (q.1≠i ∨ q.2=a)))=true
    · rw [register,ite_eq_left hs] at h
      have e : (i,a)::S=D := Option.some.inj h
      subst D
      exact ⟨fun q hq=>co q (List.mem_cons_of_mem _ hq),co _ List.mem_cons_self⟩
    · rw [register,ite_eq_right hs] at h
      cases h

theorem specialize_accept {V : Type} (T : Symbolic V) (I : Symmetric T) (L : ℕ→Letter)
    {s t : V} {S D : Memory} {w : Word}
    (h : run T s S w=some (t,D)) (co : Consistent L D) :
    (specialize T I L).walk s w=some t ∧ Consistent L S := by
  induction w generalizing s S with
  | nil =>
    have e : (s,S)=(t,D) := Option.some.inj h
    cases e
    exact ⟨rfl,co⟩
  | cons a w ih =>
    cases ee : T s a with
    | none => simp [run,ee] at h
    | some p =>
      rcases p with ⟨u,d⟩
      cases er : register S d with
      | none => simp [run,ee,er] at h
      | some U =>
        have rr : run T u U w=some (t,D) := by simpa [run,ee,er] using h
        obtain ⟨tail,coU⟩ := ih rr
        obtain ⟨coS,hd⟩ := register_backwards L er coU
        have step : (specialize T I L).edge s a=some u :=
          (concreteSlot_iff T L s u a).mpr ⟨d,ee,hd⟩
        exact ⟨by simp [Graph.walk,step,tail],coS⟩

open Lean in
run_cmd do
  for d in [``concreteSlot_iff,``specialize_refines,``register_backwards,``specialize_accept] do
    unless (← Lean.collectAxioms d).all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {d}"
end AK3.ESymbolic
