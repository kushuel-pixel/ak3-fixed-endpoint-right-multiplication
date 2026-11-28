import Mathlib.Algebra.Group.Subgroup.Basic

/-! Unbounded two-row Andrews–Curtis reachability on the slice (u,1).
With generators {x,y}, each row has precisely the seven allowed choices:
inversion, two right multiplications, and four signed generator conjugations. -/
namespace AK3.NormalReturn

variable {G : Type*} [Group G] {S : Set G}

/-- Change one row, using the other row as the multiplier. -/
inductive Update (S : Set G) (other a : G) : G → Prop where
  | invert : Update S other a a⁻¹
  | add : Update S other a (a * other)
  | sub : Update S other a (a * other⁻¹)
  | conj (g : G) (hg : g ∈ S ∨ g⁻¹ ∈ S) : Update S other a (g * a * g⁻¹)

inductive Step (S : Set G) : G × G → G × G → Prop where
  | first {a b c} : Update S b a c → Step S (a,b) (c,b)
  | second {a b c} : Update S a b c → Step S (a,b) (a,c)

abbrev Reach (S : Set G) := Relation.ReflTransGen (Step S)

private theorem reverseUpdate {a b c : G} (h : Update S b a c) : Update S b c a := by
  cases h with
  | invert => simpa using Update.invert (S := S) (other := b) (a := a⁻¹)
  | add => simpa using Update.sub (S := S) (other := b) (a := a*b)
  | sub => simpa using Update.add (S := S) (other := b) (a := a*b⁻¹)
  | conj g hg =>
    have hi : g⁻¹ ∈ S ∨ (g⁻¹)⁻¹ ∈ S := by simpa using hg.symm
    simpa [mul_assoc] using Update.conj (S := S) (other := b) (a := g*a*g⁻¹) g⁻¹ hi

private theorem reversePath {p q : G × G} (h : Reach S p q) : Reach S q p := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    cases h with
    | first hu => exact ih.head (.first (reverseUpdate hu))
    | second hu => exact ih.head (.second (reverseUpdate hu))

private theorem swapPath {p q : G × G} (h : Reach S p q) : Reach S p.swap q.swap := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    cases h with
    | first hu => exact ih.tail (.second hu)
    | second hu => exact ih.tail (.first hu)

/-- Elements by which we can append to the second row while restoring the first. -/
private def writable (S : Set G) (u : G) : Subgroup G where
  carrier := {w | ∀ z : G, Reach S (u,z) (u,z*w)}
  one_mem' := by intro z; rw [mul_one]
  mul_mem' := by
    intro a b ha hb z
    simpa [mul_assoc] using (ha z).trans (hb (z*a))
  inv_mem' := by
    intro a ha z
    simpa using reversePath (ha (z*a⁻¹))

/-- Generator conjugations alone implement conjugation by any element of their span. -/
private theorem conjugateSecond {g : G} (hg : g ∈ Subgroup.closure S) (u z : G) :
    Reach S (u,z) (u,g*z*g⁻¹) := by
  induction hg using Subgroup.closure_induction generalizing z with
  | mem g hg => exact .single (.second (.conj g (.inl hg)))
  | one => simpa using (Relation.ReflTransGen.refl : Reach S (u,z) (u,z))
  | mul a b _ _ ha hb =>
    simpa [mul_assoc] using (hb z).trans (ha (b*z*b⁻¹))
  | inv a _ ha =>
    simpa [mul_assoc] using reversePath (ha (a⁻¹*z*a))

/-- Append an element of the normal closure using generator moves and restore row one. -/
theorem append_second_of_mem_normalClosure (hgen : Subgroup.closure S = ⊤) {u w : G}
    (hw : w ∈ Subgroup.normalClosure ({u} : Set G)) (z : G) :
    Reach S (u,z) (u,z*w) := by
  have span (g : G) : g ∈ Subgroup.closure S := hgen ▸ Subgroup.mem_top g
  let N := writable S u
  have : N.Normal := by
    constructor
    intro w hw g z
    have first := conjugateSecond (span g⁻¹) u z
    have middle := hw (g⁻¹*z*(g⁻¹)⁻¹)
    have last := conjugateSecond (span g) u ((g⁻¹*z*(g⁻¹)⁻¹)*w)
    simpa [mul_assoc] using (first.trans middle).trans last
  have hu : u ∈ N := fun _ => .single (.second (.add))
  have incl : Subgroup.normalClosure ({u} : Set G) ≤ N :=
    Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr hu)
  exact incl hw z

private theorem keepRow (N : Subgroup G) [N.Normal] {a b c : G}
    (hu : Update S b a c) (ha : a ∈ N) (hb : b ∈ N) : c ∈ N := by
  cases hu with
  | invert => exact N.inv_mem ha
  | add => exact N.mul_mem ha hb
  | sub => exact N.mul_mem ha (N.inv_mem hb)
  | conj g _ => exact Subgroup.Normal.conj_mem inferInstance a ha g

private theorem keepBoth (N : Subgroup G) [N.Normal] {p q : G × G}
    (h : Reach S p q) (hp : p.1 ∈ N ∧ p.2 ∈ N) : q.1 ∈ N ∧ q.2 ∈ N := by
  induction h with
  | refl => exact hp
  | tail _ h ih =>
    cases h with
    | first hu => exact ⟨keepRow N hu ih.1 ih.2, ih.2⟩
    | second hu => exact ⟨ih.1, keepRow N hu ih.2 ih.1⟩

private theorem closureLE {u v : G} (h : Reach S (u,1) (v,1)) :
    Subgroup.normalClosure ({v} : Set G) ≤ Subgroup.normalClosure ({u} : Set G) := by
  let N := Subgroup.normalClosure ({u} : Set G)
  have hu : u ∈ N := Subgroup.subset_normalClosure (Set.mem_singleton u)
  exact Subgroup.normalClosure_le_normal
    (Set.singleton_subset_iff.mpr (keepBoth N h ⟨hu,N.one_mem⟩).1)

/-- The only endpoint obstruction in the identity-second-row slice. -/
theorem reach_one_iff_normalClosure (hgen : Subgroup.closure S = ⊤) (u v : G) :
    Reach S (u,1) (v,1) ↔
      Subgroup.normalClosure ({u} : Set G) = Subgroup.normalClosure ({v} : Set G) := by
  constructor
  · intro h
    exact le_antisymm (closureLE (reversePath h)) (closureLE h)
  · intro heq
    have hv := Subgroup.subset_normalClosure (Set.mem_singleton v)
    have hu := Subgroup.subset_normalClosure (Set.mem_singleton u)
    have build : Reach S (u,1) (u,v) := by
      simpa using append_second_of_mem_normalClosure hgen (heq.symm ▸ hv) 1
    have erase : Reach S (u,v) (1,v) := by
      have hinv : u⁻¹ ∈ Subgroup.normalClosure ({v} : Set G) :=
        (Subgroup.normalClosure _).inv_mem (heq ▸ hu)
      have eraseSecond : Reach S (v,u) (v,1) := by
        simpa using append_second_of_mem_normalClosure hgen hinv u
      exact swapPath eraseSecond
    have copy : Reach S (1,v) (v,v) := by
      simpa using (Relation.ReflTransGen.single (Step.first (Update.add (S := S) (other := v) (a := 1))))
    have clear : Reach S (v,v) (v,1) := by
      simpa using (Relation.ReflTransGen.single (Step.second (Update.sub (S := S) (other := v) (a := v))))
    exact ((build.trans erase).trans copy).trans clear

/-- When the second relator dies, the surviving relator normally generates the image. -/
private theorem singleton_top_of_pair {H : Type*} [Group H]
    (π : G →* H) (onto : Function.Surjective π) {u r : G}
    (pair_top : Subgroup.normalClosure ({u,r} : Set G) = ⊤) (hr : π r = 1) :
    Subgroup.normalClosure ({π u} : Set H) = ⊤ := by
  let N := Subgroup.normalClosure ({π u} : Set H)
  have hu : π u ∈ N := Subgroup.subset_normalClosure (Set.mem_singleton _)
  have hincl : Subgroup.normalClosure (π '' ({u,r} : Set G)) ≤ N := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨t, ht, rfl⟩
    rcases Set.mem_insert_iff.mp ht with h | h
    · exact h ▸ hu
    · simp [Set.mem_singleton_iff.mp h, hr]
  rw [← Subgroup.map_normalClosure _ π onto, pair_top,
    Subgroup.map_top_of_surjective π onto] at hincl
  exact top_unique hincl

/-- Application to a common quotient killing both second relators. -/
theorem common_image_reachable {H : Type*} [Group H]
    (π : G →* H) (onto : Function.Surjective π) (hgen : Subgroup.closure S = ⊤)
    {f r a b : G} (hs : Subgroup.normalClosure ({f,r} : Set G) = ⊤)
    (ht : Subgroup.normalClosure ({a,b} : Set G) = ⊤) (hr : π r = 1) (hb : π b = 1) :
    Reach (π '' S) (π f,1) (π a,1) := by
  have gen : Subgroup.closure (π '' S) = ⊤ := by
    rw [← MonoidHom.map_closure, hgen, Subgroup.map_top_of_surjective π onto]
  apply (reach_one_iff_normalClosure gen _ _).mpr
  exact (singleton_top_of_pair π onto hs hr).trans (singleton_top_of_pair π onto ht hb).symm

#print axioms reach_one_iff_normalClosure
#print axioms common_image_reachable
end AK3.NormalReturn
