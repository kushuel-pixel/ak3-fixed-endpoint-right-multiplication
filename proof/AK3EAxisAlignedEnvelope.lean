import AK3EAxisWedge

namespace AK3.ESymbolic.Axis
open AK3.Terminal.SPSM.E3Graph
open AK3.ESignedLoops (Signed NoSignedLoops)
open Verify.AtomicSemantics (Word)
open FreeGroup (mk invRev)

theorem both_visits_bridge {f z} {hL : Long.Legal (Mixed.family f) z.length (Mixed.tape f z)}
    (U : CyclicRead (Long.graph hL)) (l r : Fin 22) (el : Long.pside l=false)
    (er : Long.pside r=true) (L : Overlap.Visits (Long.graph hL) U.vertex U.word (.inl l))
    (R : Overlap.Visits (Long.graph hL) U.vertex U.word (.inl r)) :
    Overlap.HasBridge hL U.vertex U.word := by
  rcases Overlap.step_track_split (Long.asWalk hL U.path) with P | ⟨p,a,q,s,t,d,E,A,B,C⟩
  · have vside (i : Fin 22) (V : Overlap.Visits (Long.graph hL) U.vertex U.word (.inl i)) :
        Overlap.OnSide (Long.pside i) U.vertex := by
      obtain ⟨p,q,E,F⟩ := V
      have T := E ▸ P
      obtain ⟨s,A,_⟩ := Overlap.split_track (p:=p) T
      have W := Long.walk_map (Long.graph hL) id
        (fun v => by obtain ⟨i,j,rfl,rfl,e⟩ := v; exact (Long.chooseEdge_iff hL).mpr (.petal e)) A
      have e : s=Sum.inl i := Option.some.inj (W.symm.trans F)
      subst s
      obtain ⟨j,_,Eq,_⟩ := Mixed.petal_walk_ends P U.nonempty
      exact ⟨j,Eq,Long.petal_walk_side A j i Eq rfl⟩
    have LS := vside l L
    have RS := vside r R
    rw [el] at LS
    rw [er] at RS
    obtain ⟨i,I,A⟩ := LS
    obtain ⟨j,J,B⟩ := RS
    have E : i=j := Sum.inl.inj (I.symm.trans J)
    rw [E,B] at A
    contradiction
  · exact ⟨p,a,q,s,t,d,E,Overlap.track_to_walk hL A,B,Overlap.track_to_walk hL C⟩

theorem sameVisits_bridge {f z} {hL : Long.Legal (Mixed.family f) z.length (Mixed.tape f z)}
    {A B : CyclicRead (Long.graph hL)} (V : SameVisits A B)
    (T : Overlap.HasBridge hL A.vertex A.word) : Overlap.HasBridge hL B.vertex B.word := by
  obtain ⟨l,r,⟨i,rfl,L⟩,⟨j,rfl,R⟩,LV,RV⟩ :=
    Overlap.closed_bridge_visits_both hL (Overlap.cyclic_noBack A.reduced) T
  exact both_visits_bridge B i j L R ((V _).mp LV) ((V _).mp RV)

theorem thetaPair {p a b : Word} (D : Theta.Admissible (Theta.selected p a b))
    (C : ∀ σ, ¬Signed σ (p++a) ∧ ¬Signed σ (p++b) ∧ ¬Signed σ (a++invRev b)) :
    AcceptedPair (mk (p++a)) (mk (p++b)) :=
  pair_of_loops (Theta.noSigned_of_noCirculation D (Theta.collapse_circulations C))
    (raw_loop _ (Theta.read_first D)) (raw_loop _ (Theta.read_second D))

theorem aligned_crossing_pair {f z} (hs : Mixed.Signed f z) (hm : Mixed.other f∈z)
    (hl : z.head?=some (Mixed.main f)) (hr : z.getLast?=some (Mixed.main f))
    (U V : CyclicRead (Long.graph (Mixed.tape_legal hs hl hr))) (ne : U.vertex≠V.vertex)
    (crossing : Overlap.HasBridge (Mixed.tape_legal hs hl hr) U.vertex U.word)
    (same : U.word.head?=V.word.head?) (diff : U.word.getLast?≠V.word.getLast?) :
    AcceptedPair U.value V.value := by
  generalize E : Theta.commonSplit U.word V.word = W
  rcases W with ⟨p,a,b⟩
  have h := Theta.commonSplit_exact U.word V.word
  rw [E] at h
  obtain ⟨aE,bE,cross⟩ := h
  have pn : p≠[] := by simpa only [E] using Theta.commonSplit_nonempty U.nonempty V.nonempty same
  obtain ⟨u',P,_⟩ := walk_split _ (aE ▸ U.path)
  obtain ⟨v',Q,_⟩ := walk_split _ (bE ▸ V.path)
  have an := Theta.residual_ne hs hm hl hr U.path U.reduced U.nonempty ne P Q aE
  have bn := Theta.residual_ne hs hm hl hr V.path V.reduced V.nonempty (Ne.symm ne) Q P bE
  have tailNe : a.getLast?≠b.getLast? := by
    rw [aE,bE,Theta.rest_last an,Theta.rest_last bn] at diff
    exact diff
  have headNe := (cross.resolve_left an).resolve_left bn
  have D := Theta.admissible_of_maximal_seams pn an bn (aE ▸ U.reduced) (bE ▸ V.reduced) tailNe headNe
  have S := Overlap.exact_crossing_three_circuits hs hm hl hr (aE ▸ U.path) (bE ▸ V.path)
    (aE ▸ U.reduced) (aE ▸ U.nonempty) (bE ▸ V.nonempty) (aE ▸ crossing) ne P Q
  simpa only [CyclicRead.value,aE,bE] using thetaPair D S

theorem distinct_crossing_pair {f z} (hs : Mixed.Signed f z) (hm : Mixed.other f∈z)
    (hl : z.head?=some (Mixed.main f)) (hr : z.getLast?=some (Mixed.main f))
    (U V : CyclicRead (Long.graph (Mixed.tape_legal hs hl hr))) (ne : U.vertex≠V.vertex)
    (crossing : Overlap.HasBridge (Mixed.tape_legal hs hl hr) U.vertex U.word) :
    AcceptedPair U.value V.value := by
  by_cases shared : ∃ a, Germ U.word a ∧ Germ V.word a
  · obtain ⟨d,L,R⟩ := shared
    obtain ⟨A,Av,Ah,Avis,Avl⟩ := orient_germ U L
    obtain ⟨B,Bv,Bh,_,Bvl⟩ := orient_germ V R
    have nAB : A.vertex≠B.vertex := by simpa only [Av,Bv] using ne
    obtain ⟨X,Y,c,XC,YC,VX,_,dXY,hHead,hLast⟩ :=
      exact_max_backward hs hm hl hr A B nAB (Ah.trans Bh.symm)
    have C := sameVisits_bridge VX (sameVisits_bridge Avis crossing)
    have P := aligned_crossing_pair hs hm hl hr X Y dXY C hHead hLast
    have W := pair_conjugate P (mk c)
    rw [←XC,←YC] at W
    exact pair_unorient W Avl Bvl
  · exact wedge_pair (Overlap.actual_long_noSigned (Mixed.tape_legal hs hl hr)) U V (fun a l r=>shared ⟨a,l,r⟩)

open Lean in
run_cmd do
  for d in [``both_visits_bridge,``sameVisits_bridge,``thetaPair,``aligned_crossing_pair,``distinct_crossing_pair] do
    unless (← Lean.collectAxioms d).all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {d}"
end AK3.ESymbolic.Axis
