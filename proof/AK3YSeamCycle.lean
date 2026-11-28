import AK3YSeamLocal

namespace AK3.YSeam
open AK3.Class31Orbit (fQuot)
open AK3.WeightedExit.BrittonSpelling (Segment eval allowed cyclicOK)
noncomputable section

def path (j : ℤ) (cur : Slot) : List Slot → Slot → List Segment
  | [], z => emit j cur z
  | b::bs, z => emit j cur b ++ path j b bs z

def slotRun (j : ℤ) (s : List Slot) : fQuot := (s.map (slotValue j)).prod

private theorem head_emit (j : ℤ) (a b : Slot) :
    ∃ p : Segment, (emit j a b).head?=some p ∧ p.1=a.pos := by
  unfold emit
  split
  · exact ⟨_,rfl,rfl⟩
  · exact ⟨_,rfl,rfl⟩

private theorem head_path (j : ℤ) (a z : Slot) (s : List Slot) :
    ∃ p : Segment, (path j a s z).head?=some p ∧ p.1=a.pos := by
  cases s with
  | nil => exact head_emit j a z
  | cons b bs =>
    obtain ⟨p,hp,e⟩ := head_emit j a b
    refine ⟨p,?_,e⟩
    rw [path,List.head?_append,hp]
    rfl

private theorem path_chain (j : ℤ) (hj : j%3≠0) (a z : Slot) (s : List Slot)
    (q : ((a::s)++[z]).IsChain good) (k : ℤ) :
    (path j a s z++[(z.pos,k)]).IsChain (fun a b => allowed a b=true) := by
  induction s generalizing a with
  | nil =>
    exact seam_path j hj a z (List.isChain_pair.mp q) k
  | cons b bs ih =>
    change (a::b::(bs++[z])).IsChain good at q
    obtain ⟨hab,tail⟩ := List.isChain_cons_cons.mp q
    have htail := ih b tail
    obtain ⟨p,ep,eh⟩ := head_path j b z bs
    have hfirst := seam_path j hj a b hab p.2
    have pp : (b.pos,p.2)=p := Prod.ext eh.symm rfl
    rw [pp] at hfirst
    rcases List.isChain_append.mp hfirst with ⟨hbody,_,hbridge⟩
    rw [path,List.append_assoc]
    apply hbody.append htail
    intro x hx y hy
    rw [List.head?_append,ep] at hy
    have eq : p=y := by simpa using hy
    subst y
    exact hbridge x hx p rfl

private theorem all_zip {s t : List Segment}
    (h : List.Forall₂ (fun a b => allowed a b=true) s t) :
    (s.zip t).all (fun p => allowed p.1 p.2)=true := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp [h,ih]

theorem closed_output (j : ℤ) (hj : j%3≠0) (a : Slot) (s : List Slot)
    (h : ((a::s)++[a]).IsChain good) : cyclicOK (path j a s a)=true := by
  obtain ⟨p,hp,eh⟩ := head_path j a a s
  have q := path_chain j hj a a s h p.2
  have eq : (a.pos,p.2)=p := Prod.ext eh.symm rfl
  rw [eq] at q
  cases he : path j a s a with
  | nil => simp [he] at hp
  | cons b bs =>
    rw [he,List.head?_cons,Option.some.injEq] at hp
    subst b
    rw [he] at q
    have hw := List.isChain_cons_append_singleton_iff_forall₂.mp q
    simpa [cyclicOK] using all_zip hw

private theorem eval_append (s t : List Segment) : eval (s++t)=eval s*eval t := by
  simp [eval,List.prod_append]

theorem path_eval (j : ℤ) (a z : Slot) (s : List Slot) :
    eval (path j a s z)=suffix j a*slotRun j s*front j z := by
  induction s generalizing a with
  | nil => simpa [path,slotRun] using seam_eval j a z
  | cons b bs ih =>
    rw [path,eval_append,seam_eval,ih]
    have e : slotRun j (b::bs)=slotValue j b*slotRun j bs := rfl
    rw [e,←slot_factor]
    group

theorem closed_eval (j : ℤ) (a : Slot) (s : List Slot) :
    slotRun j (a::s)=front j a*eval (path j a s a)*(front j a)⁻¹ := by
  have e : slotRun j (a::s)=slotValue j a*slotRun j s := rfl
  rw [e,path_eval,←slot_factor]
  group

private theorem emit_length_lower (j : ℤ) (a b : Slot) : 1≤(emit j a b).length := by
  unfold emit
  split <;> simp

private theorem emit_long (j : ℤ) (a b : Slot) (h : ¬ pinched j a b) :
    (emit j a b).length=3 := by simp [emit,h]

theorem path_length_lower (j : ℤ) (a z : Slot) (s : List Slot) :
    s.length+1≤(path j a s z).length := by
  induction s generalizing a with
  | nil => exact emit_length_lower j a z
  | cons b bs ih =>
    rw [path,List.length_append,List.length_cons]
    have here := emit_length_lower j a b
    have later := ih b
    omega

/-- The cyclic wrap cannot leave every seam pinched. The output retains
one center per input plus at least one unpinched outer pair. -/
theorem closed_length_lower (j : ℤ) (hj : j%3≠0) (a : Slot) (s : List Slot)
    (h : ((a::s)++[a]).IsChain good) :
    (a::s).length+2≤(path j a s a).length := by
  cases s with
  | nil =>
    change 3≤(emit j a a).length
    rw [emit_long _ _ _ (self_not_pinched _ _)]
  | cons b bs =>
    change (a::b::(bs++[a])).IsChain good at h
    obtain ⟨hab,tail⟩ := List.isChain_cons_cons.mp h
    simp only [path,List.length_append,List.length_cons]
    by_cases po : pinched j a b
    · have pp := emit_length_lower j a b
      cases bs with
      | nil =>
        have hba := List.isChain_pair.mp tail
        have pel := adjacent_not_both_pinched j hj a b a hab hba po
        rw [path,emit_long _ _ _ pel]
        simp only [List.length_nil]
        omega
      | cons c cs =>
        have hbc := (List.isChain_cons_cons.mp tail).1
        have pel := adjacent_not_both_pinched j hj a b c hab hbc po
        rw [path,List.length_append,emit_long _ _ _ pel,List.length_cons]
        have later := path_length_lower j c a cs
        omega
    · rw [emit_long _ _ _ po]
      have later := path_length_lower j b a bs
      omega

theorem closed_spelling (j : ℤ) (hj : j%3≠0) (a : Slot) (s : List Slot)
    (h : ((a::s)++[a]).IsChain good) :
    ∃ (out : List Segment) (c : fQuot),
      cyclicOK out=true ∧ slotRun j (a::s)=c*eval out*c⁻¹ ∧
      (a::s).length+2≤out.length :=
  ⟨path j a s a,front j a,closed_output j hj a s h,closed_eval j a s,closed_length_lower j hj a s h⟩

end
open Lean in
run_cmd do
  for d in [``closed_output,``path_eval,``closed_eval,``path_length_lower,
      ``closed_length_lower,``closed_spelling] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.YSeam
