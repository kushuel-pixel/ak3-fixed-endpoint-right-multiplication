import SeamPruned

namespace AK3.SSeven.FreeCap.Seam
open Equiv BandOverlay BandDeletion CapSchedule SewnCount ScaffoldBands Surgery Scaffold

variable {D : Type} [Finite D] [DecidableEq D]

def Signed (lab : D → Letter) (es : List (D×D)) : Prop :=
  ∀ d∈used es, lab (bandPerm es d) = reflected (lab d)

theorem reflected_twice (l : Letter) : reflected (reflected l)=l := by
  obtain ⟨g,s⟩ := l
  cases s <;> rfl

omit [Finite D] in
theorem signed_of_pairs {lab : D → Letter} {es : List (D×D)}
    (nd : (used es).Nodup) (h : ∀ e∈es, lab e.2=reflected (lab e.1)) : Signed lab es := by
  intro d md
  obtain ⟨⟨a,b⟩,m,e|e⟩ := used_mem.mp md
  · subst d
    rw [(partners es nd a b m).1]
    exact h (a,b) m
  · subst d
    rw [(partners es nd a b m).2,h (a,b) m,reflected_twice]

omit [Finite D] in
theorem pull_sign {rot : Perm D} {es rest : List (D×D)} {a b : D} {lab : D → Letter}
    (h : Pull rot es a b rest) (nd : (used es).Nodup) (sg : Signed lab es) :
    lab b=reflected (lab a) ∧ Signed lab rest := by
  have eq : Signed lab (rest++[(a,b)]) := by
    intro d hd
    rw [←h.product_exact]
    exact sg d (h.used_exact.mem_iff.mpr ((used_pair_end rest a b).mem_iff.mp hd))
  have nd2 := pull_nodup h nd
  have out := eq a ((used_pair_end rest a b).mem_iff.mpr (by simp))
  rw [(partners _ nd2 a b (by simp)).1] at out
  refine ⟨out,?_⟩
  apply signed_of_pairs ((used_pair_end rest a b).nodup_iff.mp nd2 |> List.nodup_cons.mp |>
    And.right |> List.nodup_cons.mp |> And.right)
  intro e m
  obtain ⟨x,y⟩ := e
  have m2 : (x,y)∈rest++[(a,b)] := List.mem_append_left _ m
  have sign := eq x (used_mem.mpr ⟨(x,y),m2,.inl rfl⟩)
  rwa [(partners _ nd2 x y m2).1] at sign

omit [Finite D] in
theorem spliced_sign {rot : Perm D} {es out : List (D×D)} {a b : D} {lab : D → Letter}
    (tr : Spliced rot a b es out) (nd : (used es).Nodup) (nd2 : (used out).Nodup)
    (sg : Signed lab es) (opp : lab b=reflected (lab a)) : Signed lab out := by
  cases tr with
  | paired p => exact (pull_sign p nd sg).2
  | @distinct x y tail rest ne p q =>
    obtain ⟨hy,st⟩ := pull_sign p nd sg
    have nt := (List.nodup_cons.mp (List.nodup_cons.mp (p.used_exact.nodup_iff.mp nd)).2).2
    obtain ⟨hx,sr⟩ := pull_sign q nt st
    have xy : lab y=reflected (lab x) := by
      rw [hy,opp,reflected_twice,hx,reflected_twice]
    apply signed_of_pairs nd2
    intro e hm
    rcases List.mem_append.mp hm with r|r
    · obtain ⟨u,v⟩ := e
      have rr := (List.nodup_cons.mp (List.nodup_cons.mp
        (q.used_exact.nodup_iff.mp nt)).2).2
      have sign := sr u (used_mem.mpr ⟨(u,v),r,.inl rfl⟩)
      rwa [(partners rest rr u v r).1] at sign
    · obtain rfl := List.mem_singleton.mp r
      exact xy

def exactLabel (ds : List Cell) : Augmented ds → Letter
  | .inl (b,_) => readOuter ds b
  | .inr f => Anchored.read f

theorem old_label (ds : List Cell) (d : Occurrence 0 ds) :
    exactLabel ds (oldToNew ds d)=d.val.letter := by
  have h : attachIndex ds ((attachEquiv ds).symm d)=d :=
    (attachEquiv ds).apply_symm_apply d
  unfold oldToNew
  generalize (attachEquiv ds).symm d = u at h ⊢
  cases u <;> exact congrArg (fun d : Occurrence 0 ds => d.val.letter) h

theorem signed_base (ds : List Cell) : Signed (exactLabel ds) (baseBands ds) := by
  apply signed_of_pairs (base_unique ds)
  intro e he
  rcases List.mem_map.mp he with ⟨p,hp,rfl⟩
  change exactLabel ds (oldToNew ds p.2) = reflected (exactLabel ds (oldToNew ds p.1))
  rw [old_label,old_label,←(scaffold_pair_rule 0 ds p hp).1]
  cases p.1.val.letter.2 <;> rfl

theorem scheduled_signed {ds : List Cell} {live : List (Boundary ds)} {es out : BandList ds}
    (tr : Schedule ds live es out) (s : Stage ds live es) (sg : Signed (exactLabel ds) es) :
    Signed (exactLabel ds) out := by
  induction tr with
  | done => exact sg
  | step inv sp next _ ih =>
    exact ih next (spliced_sign sp s.matching next.matching sg inv)

#print axioms spliced_sign
#print axioms signed_base
#print axioms scheduled_signed
end AK3.SSeven.FreeCap.Seam
