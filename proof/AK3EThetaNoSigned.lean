import AK3EThetaArmRank

namespace AK3.ESymbolic.Theta
open Verify.AtomicSemantics (Letter Word)
open AK3.Terminal.SPSM.E3Graph
open AK3.ESignedLoops (Signed NoSignedLoops)
open FreeGroup (invRev)

theorem signed_inv {s : Signs} {w : Word} (H : Signed s w) :
    Signed (opposite s) (invRev w) := by
  intro a ha
  change a∈(w.map AK3.Terminal.SPSM.E3Graph.flip).reverse at ha
  rw [List.mem_reverse] at ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  change (!b.2)= !(s b.1)
  rw [H b hb]

theorem opposite_opposite (s : Signs) : opposite (opposite s)=s := by
  funext a
  simp [opposite]

theorem signed_reverse_of_opposite {s : Signs} {w : Word} (H : Signed (opposite s) w) :
    Signed s (invRev w) := opposite_opposite s ▸ signed_inv H

theorem signed_append {s : Signs} {a b : Word} (A : Signed s a) (B : Signed s b) :
    Signed s (a++b) := by
  intro c h
  rcases List.mem_append.mp h with H | H
  · exact A c H
  · exact B c H

def NoCirculation (W : Wires) : Prop :=
  ∀ (σ : Signs) (i j : Fin 3), i≠j → ¬ Signed σ (W i++invRev (W j))

theorem no_conflicting_arms {W} (A : Admissible W) (N : NoCirculation W)
    (σ : Signs) (i j : Fin 3) (Up : Signed σ (W i)) (Down : Signed (opposite σ) (W j)) :
    False := by
  by_cases h : i=j
  · subst j
    have p := List.length_pos_iff.mpr (A.nonempty i)
    exact (uniform_neg_index Down p) (uniform_index Up p)
  · exact N σ i j h (signed_append Up (signed_reverse_of_opposite Down))

def height (T : Int) (K : Fin 3 → Nat → Int) : Point→Int
  | .inl false => 0
  | .inl true => T
  | .inr (k,i) => K k i

theorem height_position {W : Wires} {T : Int} {K : Fin 3→Nat→Int}
    (one : ∀ j, K j 0=0) (two : ∀ j, K j (W j).length=T) (k : Fin 3) (i : Nat) :
    height T K (position W k i)=K k i := by
  by_cases z : i=0
  · subst i; simp [position,height,one]
  · by_cases e : i=(W k).length
    · have ne : W k≠[] := by intro h; apply z; simpa [h] using e
      simp [position,e,height,two,ne]
    · simp [position,z,e,height]

theorem all_levels {W} (A : Admissible W) (N : NoCirculation W) (σ : Signs) :
    ∃ H : Point→Int, ∀ u v a, Step W u a v → a.2=σ a.1 → H u<H v := by
  classical
  let margin : Int := 1+(W 0).length+(W 1).length+(W 2).length
  have marg (i : Fin 3) : ((W i).length : Int)≤margin := by
    fin_cases i <;> dsimp [margin] <;> omega
  let target : Int := if (∃ i, Signed σ (W i)) then margin
                       else if (∃ j, Signed (opposite σ) (W j)) then -margin else 0
  have up (i : Fin 3) (H : Signed σ (W i)) : ((W i).length:Int)≤target := by
    simpa [target,show ∃ i, Signed σ (W i) from ⟨i,H⟩] using marg i
  have down (j : Fin 3) (H : Signed (opposite σ) (W j)) : target≤ -((W j).length:Int) := by
    have e : ¬ ∃ i, Signed σ (W i) := by
      rintro ⟨i,R⟩
      exact no_conflicting_arms A N σ i j R H
    have g : ∃ j, Signed (opposite σ) (W j) := ⟨j,H⟩
    simp [target,e,g]
    have x := marg j
    omega
  choose K one two L using (fun i : Fin 3 => arm_levels σ (W i) target (up i) (down i))
  refine ⟨height target K,?_⟩
  intro u v a Step' S
  rcases step_cases Step' with ⟨k,i,hi,rfl,rfl,rfl⟩ | ⟨k,i,hi,rfl,rfl,rfl⟩ <;>
    rw [height_position one two,height_position one two]
  · exact (L k i hi).1 S
  · have E : (W k)[i].2≠σ (W k)[i].1 := by
      intro e
      change (!(W k)[i].2)=σ (W k)[i].1 at S
      rw [←e] at S
      have impossible : ∀ b : Bool, (!b) ≠ b := by decide +kernel
      exact impossible _ S
    exact (L k i hi).2 E

theorem noSigned_of_noCirculation {W} (A : Admissible W) (N : NoCirculation W) :
    NoSignedLoops (graph A) := by
  intro σ u w hne hs R
  obtain ⟨H,inc⟩ := all_levels A N σ
  have high {u v w} (P : (graph A).walk u w=some v) (S : Signed σ w) :
      H u+(w.length:Int)≤H v := by
    induction w generalizing u with
    | nil =>
      have e : u=v := Option.some.inj P
      subst v
      simp
    | cons a w ih =>
      obtain ⟨t,e,Q⟩ := walk_split (graph A) (show (graph A).walk u ([a]++w)=some v from P)
      have E : pick W u a=some t := by simpa [Graph.walk,graph] using e
      have T := inc u t a ((picked_iff A).mp E) (S _ List.mem_cons_self)
      have B := ih Q (fun b hb => S b (.tail _ hb))
      simp only [List.length_cons,Nat.cast_add]
      omega
  have h := high R hs
  have z := List.length_pos_iff.mpr hne
  omega

theorem noSigned_iff_noCirculation {W} (A : Admissible W) :
    NoSignedLoops (graph A) ↔ NoCirculation W := by
  constructor
  · intro H σ i j _ R
    have P := walk_join (graph A) (arm_read A i) (walk_inv _ (arm_read A j))
    have ne : W i++invRev (W j)≠[] := fun e => A.nonempty i (List.append_eq_nil_iff.mp e).1
    exact H σ _ _ ne R P
  · exact noSigned_of_noCirculation A

open Lean in
run_cmd do
  for d in [``no_conflicting_arms,``all_levels,``noSigned_of_noCirculation,``noSigned_iff_noCirculation] do
    unless (← Lean.collectAxioms d).all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {d}"
end AK3.ESymbolic.Theta
