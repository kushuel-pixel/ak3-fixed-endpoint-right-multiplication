import AK3TerminalSPSME3Potential

namespace AK3.Terminal.SPSM.E3Graph
open FreeGroup
open Verify.AtomicSemantics (Letter Word)

-- Port of the pinned Class31 CP014 exact free-word rotation proof.
def flipC (a : Letter) : Letter := (a.1,!a.2)
private def goodC (a b : Letter) : Prop := a.1 = b.1 → a.2 = b.2

private theorem flipC_flip (a : Letter) : flipC (flipC a) = a := by
  rcases a with ⟨i,s⟩
  cases s <;> rfl

private theorem badC_eq {a b : Letter} (h : ¬ goodC a b) : a = flipC b := by
  rcases a with ⟨i,x⟩
  rcases b with ⟨j,y⟩
  by_cases e : i = j
  · subst j
    cases x <;> cases y <;> simp [goodC,flipC] at h ⊢
  · exact False.elim (h fun he => (e he).elim)

private theorem invSingle (a : Letter) : invRev [a] = [flipC a] := rfl

theorem reduced_mk_injective {a b : Word} (ha : IsReduced a) (hb : IsReduced b)
    (h : (mk a : Verify.F) = mk b) : a = b := by
  simpa only [toWord_mk,isReduced_iff_reduce_eq.mp ha,isReduced_iff_reduce_eq.mp hb]
    using congrArg FreeGroup.toWord h

/-- The only two shortening cases for a final letter of the conjugator
are rotations of the signed cyclic word. -/
theorem letter_rotation (a : Word) (c : Letter)
    (h : a.head? = some (flipC c) ∨ a.getLast? = some c) :
    ∃ b : Word, List.IsRotated a b ∧
      (mk b : Verify.F) = mk [c] * mk a * (mk [c])⁻¹ := by
  rcases h with hf | hl
  · obtain ⟨t,he⟩ := List.head?_eq_some_iff.mp hf
    refine ⟨t ++ [flipC c],?_,?_⟩
    · rw [he]
      change List.IsRotated ([flipC c] ++ t) (t ++ [flipC c])
      exact List.isRotated_append
    · rw [he]
      change (mk (t ++ [flipC c]) : Verify.F) = mk [c] * mk ([flipC c] ++ t) * (mk [c])⁻¹
      simp only [← invSingle c,← mul_mk,← inv_mk]
      group
  · obtain ⟨t,he⟩ := List.getLast?_eq_some_iff.mp hl
    refine ⟨c :: t,?_,?_⟩
    · rw [he]
      change List.IsRotated (t ++ [c]) ([c] ++ t)
      exact List.isRotated_append
    · rw [he]
      change (mk ([c] ++ t) : Verify.F) = mk [c] * mk (t ++ [c]) * (mk [c])⁻¹
      simp only [← mul_mk]
      group

/-- With neither seam cancelling, the longer word is freely reduced; its
first and last letters cancel, so it is not cyclically reduced. -/
theorem intact_conjugation (a g : Word) (c : Letter)
    (an : a ≠ []) (ar : IsReduced a) (gr : IsReduced (g ++ [c]))
    (hf : a.head? ≠ some (flipC c)) (hl : a.getLast? ≠ some c) :
    let w := (g ++ [c]) ++ a ++ invRev (g ++ [c])
    IsReduced w ∧ ¬ IsCyclicallyReduced w := by
  let u := g ++ [c]
  have un : u ≠ [] := by simp [u]
  have ul : u.getLast? = some c := by exact List.getLast?_concat
  have ui : (invRev u).head? = some (flipC c) := by
    change (invRev (g ++ [c])).head? = _
    rw [invRev_append,invSingle]
    rfl
  obtain ⟨ah,at',ahe⟩ := List.exists_cons_of_ne_nil an
  let al := a.getLast an
  have ahe' : a.head? = some ah := by rw [ahe]; rfl
  have ale' : a.getLast? = some al := List.getLast?_eq_some_iff.mpr
    ⟨a.dropLast,(List.dropLast_concat_getLast an).symm⟩
  have joinL : goodC c ah := by
    by_contra h
    have e : ah = flipC c := by
      simpa only [flipC_flip] using (congrArg flipC (badC_eq h)).symm
    exact hf (ahe'.trans (congrArg some e))
  have joinR : goodC al (flipC c) := by
    by_contra h
    have e : al = c := (badC_eq h).trans (flipC_flip c)
    exact hl (ale'.trans (congrArg some e))
  have rA : IsReduced (u ++ a) := by
    refine List.isChain_append.mpr ⟨gr,ar,?_⟩
    intro l h₁ r h₂
    simp [ul,ahe'] at h₁ h₂
    subst l; subst r
    exact joinL
  have rI : IsReduced (invRev u) := isReduced_iff_reduce_eq.mpr
    (by rw [reduce_invRev,isReduced_iff_reduce_eq.mp gr])
  have rB : IsReduced (u ++ a ++ invRev u) := by
    refine List.isChain_append.mpr ⟨rA,rI,?_⟩
    intro l h₁ r h₂
    simp [List.getLast?_append,ale',ui] at h₁ h₂
    subst l; subst r
    exact joinR
  refine ⟨rB,?_⟩
  intro hc
  obtain ⟨i,it,ih⟩ := List.exists_cons_of_ne_nil un
  have hb : (u ++ a ++ invRev u).head? = some i := by
    simp only [List.head?_append,ih,List.head?_cons,Option.some_or]
  have he : (u ++ a ++ invRev u).getLast? = some (flipC i) := by
    have hh : (invRev u).getLast? = some (flipC i) := by
      rw [ih, invRev_cons, invSingle, List.getLast?_concat]
    simp only [List.getLast?_append,hh,Option.some_or]
  change IsCyclicallyReduced (u ++ a ++ invRev u) at hc
  have he' : flipC i ∈ (u ++ a ++ invRev u).getLast? := by rw [he]; simp
  have hb' : i ∈ (u ++ a ++ invRev u).head? := by rw [hb]; simp
  have bad := hc.2 _ he' _ hb' (show (flipC i).1=i.1 from rfl)
  rcases i with ⟨j,is⟩
  cases is <;> simp [flipC] at bad

private theorem prefer_some {α : Type*} (o p : Option α) (h : o ≠ none) :
    o.or p = o := by
  cases o with
  | none => exact (h rfl).elim
  | some _ => rfl

/-- Exact rotation by an arbitrary cut; no hypothesis on which letters are moved. -/
theorem cyclic_swap (u v : Word) (h : IsCyclicallyReduced (u ++ v)) :
    IsCyclicallyReduced (v ++ u) := by
  by_cases hu : u = []
  · simpa [hu] using h
  by_cases hv : v = []
  · simpa [hv] using h
  have oldEnd : (u ++ v).getLast? = v.getLast? := by
    rw [List.getLast?_append]
    exact prefer_some _ _ (fun hn => hv (List.getLast?_eq_none_iff.mp hn))
  have oldStart : (u ++ v).head? = u.head? := by
    rw [List.head?_append]
    exact prefer_some _ _ (fun hn => hu (List.head?_eq_none_iff.mp hn))
  have newEnd : (v ++ u).getLast? = u.getLast? := by
    rw [List.getLast?_append]
    exact prefer_some _ _ (fun hn => hu (List.getLast?_eq_none_iff.mp hn))
  have newStart : (v ++ u).head? = v.head? := by
    rw [List.head?_append]
    exact prefer_some _ _ (fun hn => hv (List.head?_eq_none_iff.mp hn))
  have hs := List.isChain_append.mp h.1
  rw [isCyclicallyReduced_iff, newEnd, newStart]
  refine ⟨List.isChain_append.mpr ⟨hs.2.1,hs.1,?_⟩, hs.2.2⟩
  intro a ha b hb
  exact h.2 a (by simpa only [oldEnd] using ha) b (by simpa only [oldStart] using hb)

theorem rotation_split {a b : Word} (h : List.IsRotated a b) :
    ∃ p q, a = p ++ q ∧ b = q ++ p := by
  obtain ⟨n,hn⟩ := h
  refine ⟨a.take (n%a.length),a.drop (n%a.length),(List.take_append_drop _ _).symm,?_⟩
  exact hn.symm.trans List.rotate_eq_drop_append_take_mod

theorem rotated_cyclic {a b : Word} (h : List.IsRotated a b)
    (ha : IsCyclicallyReduced a) : IsCyclicallyReduced b := by
  obtain ⟨p,q,hp,hq⟩ := rotation_split h
  rw [hp] at ha
  rw [hq]
  exact cyclic_swap p q ha

theorem conj_spelling_rotated (g a b : Word)
    (gr : IsReduced g) (ca : IsCyclicallyReduced a) (cb : IsCyclicallyReduced b)
    (e : (mk b : Verify.F) = mk g * mk a * (mk g)⁻¹) :
    List.IsRotated a b := by
  have nilMk : (mk ([] : Word) : Verify.F) = 1 := rfl
  by_cases ae : a = []
  · have eqB : (mk b : Verify.F) = mk [] := by rw [e,ae,nilMk,mul_one,mul_inv_cancel]
    have hb := reduced_mk_injective cb.1 IsReduced.nil eqB
    rw [ae,hb]
  by_cases ge : g = []
  · have hB : (mk b : Verify.F) = mk a := by rw [e,ge,nilMk,one_mul,inv_one,mul_one]
    rw [reduced_mk_injective cb.1 ca.1 hB]
  let c := g.getLast ge
  let k := g.dropLast
  have gEq : g = k ++ [c] := (List.dropLast_concat_getLast ge).symm
  have rk : IsReduced k := gr.infix ⟨[],[c],by simpa only [List.nil_append] using gEq.symm⟩
  by_cases hs : a.head? = some (flipC c) ∨ a.getLast? = some c
  · obtain ⟨a',hr,he⟩ := letter_rotation a c hs
    have er : (mk b : Verify.F) = mk k * mk a' * (mk k)⁻¹ := by
      rw [e,he,gEq]
      simp only [← mul_mk]
      group
    exact hr.trans (conj_spelling_rotated k a' b rk (rotated_cyclic hr ca) cb er)
  · have f : a.head? ≠ some (flipC c) := fun h => hs (Or.inl h)
    have l : a.getLast? ≠ some c := fun h => hs (Or.inr h)
    have gR : IsReduced (k ++ [c]) := gEq ▸ gr
    obtain ⟨r, nc⟩ := intact_conjugation a k c ae ca.1 gR f l
    have q : (mk b : Verify.F) = mk ((k ++ [c]) ++ a ++ invRev (k ++ [c])) := by
      rw [e,gEq]
      simp only [← mul_mk,← inv_mk]
    exact False.elim (nc (reduced_mk_injective cb.1 r q ▸ cb))
termination_by g.length
decreasing_by
  rw [List.length_dropLast]
  have hg : 0 < g.length := List.length_pos_iff.mpr ge
  omega


/-- Both cyclic cores of conjugates can be read as the very same
literal closed word, at (possibly shifted) vertices. -/
theorem common_core {V W : Type} {G : Graph V} {T : Graph W} {u : V} {s : W}
    {g h c : Verify.F} (hg : g∈loops G u) (hh : h∈loops T s)
    (eq : h=c*g*c⁻¹) :
    ∃ v t, G.walk v (reduceCyclically g.toWord)=some v ∧
      T.walk t (reduceCyclically g.toWord)=some t := by
  let a := reduceCyclically g.toWord
  let b := reduceCyclically h.toWord
  let p : Verify.F := mk (reduceCyclically.conjugator g.toWord)
  let q : Verify.F := mk (reduceCyclically.conjugator h.toWord)
  have core (z : Verify.F) :
      z=mk (reduceCyclically.conjugator z.toWord)*mk (reduceCyclically z.toWord)*
        (mk (reduceCyclically.conjugator z.toWord))⁻¹ := by
    rw [inv_mk, mul_mk, mul_mk,reduceCyclically.conj_conjugator_reduceCyclically,mk_toWord]
  have ga : g=p*mk a*p⁻¹ := core g
  have hb : h=q*mk b*q⁻¹ := core h
  let d : Verify.F := q⁻¹*c*p
  have step : (mk b : Verify.F)=d*mk a*d⁻¹ := by
    calc
      mk b=q⁻¹*h*q := by rw [hb]; group
      _=d*mk a*d⁻¹ := by rw [eq,ga]; dsimp only [d]; group
  have rot := conj_spelling_rotated d.toWord a b isReduced_toWord
    (reduceCyclically.isCyclicallyReduced isReduced_toWord)
    (reduceCyclically.isCyclicallyReduced isReduced_toWord)
    (by simpa only [mk_toWord] using step)
  obtain ⟨v,hv⟩ := loop_cyclic_core G hg
  obtain ⟨t,ht⟩ := loop_cyclic_core T hh
  obtain ⟨x,y,ex,ey⟩ := rotation_split rot
  change T.walk t b=some t at ht
  rw [ey] at ht
  obtain ⟨t',p₁,p₂⟩ := walk_split T ht
  refine ⟨v,t',hv,?_⟩
  change T.walk t' a=some t'
  rw [ex]
  exact walk_join T p₂ p₁

open Lean in
run_cmd do
 for d in [``conj_spelling_rotated,``common_core] do
  let ax ← Lean.collectAxioms d
  unless ax.all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
   throwError m!"Unexpected axioms: {ax}"
end AK3.Terminal.SPSM.E3Graph
