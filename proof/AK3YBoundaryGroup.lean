import AK3YBoundaryCycle

namespace AK3.YBoundary
open AK3.Class31Orbit (fQuot)
open AK3.WeightedExit (r)
open AK3.YSeam (Slot good fromPair)
open AK3.WeightedExit.BrittonSpelling (Segment eval cyclicOK)
open AK3.LeadingN (height height_conj)
open AK3.RestartExit (degree)
noncomputable section

def shifted (δ : Relative) : fQuot := δ.value*r*δ.value⁻¹
def gen (δ : Relative) (b : Bool) : fQuot := if b then shifted δ else r
def K (δ : Relative) : Subgroup fQuot := Subgroup.closure {r,shifted δ}
def liftMate (δ : Relative) : FreeGroup Bool →* fQuot := FreeGroup.lift (gen δ)

private theorem range_eq (δ : Relative) : (liftMate δ).range=K δ := by
  unfold liftMate K
  rw [FreeGroup.range_lift_eq_closure]
  congr 1
  ext w
  constructor
  · rintro ⟨b,rfl⟩
    cases b <;> simp [gen]
  · intro h
    rcases (show w=r ∨ w=shifted δ by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using h)
      with e|e
    · exact ⟨false,e.symm⟩
    · exact ⟨true,e.symm⟩

private theorem slot_signed (δ : Relative) (a b : Bool) :
    slotValue δ ⟨a,b⟩ = if b then gen δ a else (gen δ a)⁻¹ := by
  cases a <;> cases b <;>
    simp [slotValue,toggle,gen,shifted,mul_assoc]

theorem lift_run (δ : Relative) (s : List (Bool×Bool)) :
    liftMate δ (FreeGroup.mk s)=slotRun δ (s.map fromPair) := by
  unfold liftMate
  rw [FreeGroup.lift_mk]
  unfold slotRun
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro p _
  rcases p with ⟨a,b⟩
  rw [Function.comp_apply]
  change (bif b then gen δ a else (gen δ a)⁻¹) = slotValue δ ⟨a,b⟩
  rw [slot_signed]
  cases b <;> rfl

private theorem pair_good {p q : Bool×Bool} (h : p.1=q.1 → p.2=q.2) :
    good (fromPair p) (fromPair q) := by
  unfold fromPair good
  by_cases e : p.1=q.1
  · exact Or.inr (h e)
  · exact Or.inl e

private theorem cyclic_to_chain {a : Bool×Bool} {s : List (Bool×Bool)}
    (h : FreeGroup.IsCyclicallyReduced (a::s)) :
    ((fromPair a::s.map fromPair)++[fromPair a]).IsChain good := by
  have inner : ((a::s).map fromPair).IsChain good :=
    List.isChain_map_of_isChain fromPair (fun _ _ hp => pair_good hp) h.1
  have bridge : ((a::s)++[a]).IsChain (fun p q => p.1=q.1 → p.2=q.2) := by
    apply List.IsChain.append h.1 (List.IsChain.singleton a)
    intro x hx y hy
    have yy : a=y := by simpa using hy
    subst y
    exact h.2 x hx a rfl
  have mapped := List.isChain_map_of_isChain fromPair (fun _ _ hp => pair_good hp) bridge
  simpa only [List.map_append,List.map_cons,List.map_nil] using mapped

private theorem gen_height (δ : Relative) (b : Bool) : height degree (gen δ b)=1 := by
  cases b
  · exact AK3.RawCN.r_height
  · exact (height_conj degree _ _).trans AK3.RawCN.r_height

private theorem slot_height_lower (δ : Relative) (a : Slot) :
    -1≤height degree (slotValue δ a) ∧ height degree (slotValue δ a)≤1 := by
  rcases a with ⟨a,b⟩
  rw [slot_signed]
  have e : (degree (gen δ a)).toAdd=1 := gen_height δ a
  cases b
  · change -1≤(degree (gen δ a)⁻¹).toAdd ∧ (degree (gen δ a)⁻¹).toAdd≤1
    rw [degree.map_inv]
    change -1≤-(degree (gen δ a)).toAdd ∧ -(degree (gen δ a)).toAdd≤1
    simp [e]
  · change -1≤(degree (gen δ a)).toAdd ∧ (degree (gen δ a)).toAdd≤1
    simp [e]

theorem slotRun_height (δ : Relative) (s : List Slot) :
    -(s.length:ℤ) ≤ height degree (slotRun δ s) ∧
       height degree (slotRun δ s) ≤ (s.length:ℤ) := by
  induction s with
  | nil =>
    change -(0:ℤ)≤(degree 1).toAdd ∧ (degree 1).toAdd≤0
    rw [degree.map_one]
    decide
  | cons a t ih =>
    have e : slotRun δ (a::t)=slotValue δ a*slotRun δ t := rfl
    rw [e]
    have he : height degree (slotValue δ a*slotRun δ t)=
        height degree (slotValue δ a)+height degree (slotRun δ t) := by
      unfold height
      rw [degree.map_mul]
      rfl
    rw [he,List.length_cons]
    have localH := slot_height_lower δ a
    omega

/-- Every nonidentity element in the two-label subgroup is conjugate
to an exact cyclically checked spelling strictly longer than its height. -/
theorem subgroup_element_long (δ : Relative) (hd : δ.Good) (w : fQuot) (hw : w∈K δ)
    (hn : w≠1) :
    ∃ (s : List Segment) (c : fQuot),
      cyclicOK s=true ∧ w=c*eval s*c⁻¹ ∧
      0<s.length ∧ -((s.length:ℤ))≤3*height degree w ∧ 3*height degree w≤(s.length:ℤ) := by
  rw [←range_eq] at hw
  obtain ⟨W,hW⟩ := hw
  let old := W.toWord
  let middle := FreeGroup.reduceCyclically old
  let d := liftMate δ (FreeGroup.mk (FreeGroup.reduceCyclically.conjugator old))
  have hh : w=d*slotRun δ (middle.map fromPair)*d⁻¹ := by
    rw [←hW,← FreeGroup.mk_toWord (x:=W)]
    change liftMate δ (FreeGroup.mk old)=_
    rw [←FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically old,
      ←FreeGroup.mul_mk,←FreeGroup.mul_mk,←FreeGroup.inv_mk]
    simp only [MonoidHom.map_mul,MonoidHom.map_inv]
    rw [←lift_run]
  have reduced : FreeGroup.IsCyclicallyReduced middle :=
    FreeGroup.reduceCyclically.isCyclicallyReduced FreeGroup.isReduced_toWord
  cases e : middle with
  | nil =>
    rw [e] at hh
    have zero : slotRun δ (([] : List (Bool×Bool)).map fromPair)=1 := rfl
    rw [zero,mul_one,mul_inv_cancel] at hh
    exact False.elim (hn hh)
  | cons a t =>
    rw [e] at reduced hh
    let labels := t.map fromPair
    have chain := cyclic_to_chain reduced
    obtain ⟨s,hc,hword,hLen⟩ := closed_exact δ hd (fromPair a) labels chain
    let c := front δ (fromPair a)
    have hh' : w=d*slotRun δ (fromPair a::labels)*d⁻¹ := hh
    have shape : w=(d*c)*eval s*(d*c)⁻¹ := by rw [hh',hword]; dsimp only [c]; group
    have bound := slotRun_height δ (fromPair a::labels)
    have q : height degree w=height degree (slotRun δ (fromPair a::labels)) := by
      rw [hh',height_conj]
    rw [q]
    exact ⟨s,d*c,hc,shape,by omega,by simp only [List.length_cons] at bound; omega,
      by simp only [List.length_cons] at bound; omega⟩

end
open Lean in
run_cmd do
  for d in [``lift_run,``slotRun_height,``subgroup_element_long] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.YBoundary
