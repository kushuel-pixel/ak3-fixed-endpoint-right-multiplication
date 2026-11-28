import AK3TerminalNormalTail

namespace AK3.Terminal.Normalize
open AK3.Class31Orbit (fQuot fy)
open AK3.WeightedExit.BrittonSpelling (Segment eval allowed cyclicOK)

inductive Wrap where
  | done (anchor core : Stack)
  | again (anchor shorter : Stack)

def stretch (a : Segment) (d : ℤ) : ℤ :=
  if a.1 then 3*(d/4) else 4*(d/3)

def wrap (p : Stack) : Wrap :=
  match p with
  | (n,[]) => .done (0,[]) (n,[])
  | (n,a::t) =>
    match t.reverse with
    | [] => .done (n,[]) (0,[addGap n a])
    | b::ts =>
      if allowed (addGap n b) a then
        .done (n,[]) (0,a::ts.reverse++[addGap n b])
      else
        .again (n,[a]) (tailY (stretch b (b.2+n)+a.2) (0,ts.reverse))

def Done (p : Stack) : Prop := cyclicOK p.2=true ∧ (p.2≠[] → p.1=0)
def Sound (p a q : Stack) : Prop := interp p=interp a*interp q*(interp a)⁻¹

private theorem pure (n : ℤ) : interp (n,[])=fy^n := by
  change fy^n*1=fy^n
  rw [mul_one]

private theorem zeroLead (s : List Segment) : interp (0,s)=eval s := by
  simp [interp]

private theorem wrap_empty (n : ℤ) : wrap (n,[])=.done (0,[]) (n,[]) := rfl
private theorem wrap_single (n : ℤ) (a : Segment) :
    wrap (n,[a])=.done (n,[]) (0,[addGap n a]) := rfl

private theorem wrap_snoc (n : ℤ) (a b : Segment) (s : List Segment) :
    wrap (n,a::(s++[b]))=
      if allowed (addGap n b) a then .done (n,[]) (0,a::(s++[addGap n b]))
      else .again (n,[a]) (tailY (stretch b (b.2+n)+a.2) (0,s)) := by
  simp [wrap,List.cons_append,List.reverse_append]

private theorem honest_snoc (n : ℤ) (a b : Segment) (s : List Segment) :
    Sound (n,a::(s++[b])) (n,[]) (0,a::(s++[addGap n b])) := by
  unfold Sound
  rw [pure,zeroLead]
  simp only [interp,eval_cons,eval_append,addGap,show eval []=1 from rfl,mul_one,zpow_add]
  group

private theorem honest_single (n : ℤ) (a : Segment) :
    Sound (n,[a]) (n,[]) (0,[addGap n a]) := by
  unfold Sound
  rw [pure,zeroLead,eval_addGap]
  change fy^n*eval [a]=_
  group

private theorem honest_pinch (n : ℤ) (a b : Segment) (s : List Segment)
    (h : allowed (addGap n b) a=false) :
    Sound (n,a::(s++[b])) (n,[a]) (tailY (stretch b (b.2+n)+a.2) (0,s)) := by
  unfold Sound
  have eq : stable b.1*fy^(b.2+n)*stable a.1=fy^(stretch b (b.2+n)) :=
    pinch_eval b.1 (b.2+n) a h
  rw [tailY_eval,zeroLead,zpow_add,←eq,zpow_add]
  change fy^n*eval ((a::s)++[b]) =
    (fy^n*eval [a])*(eval s*(stable b.1*(fy^b.2*fy^n)*stable a.1*fy^a.2))*(fy^n*eval [a])⁻¹
  rw [eval_append]
  simp only [eval_cons,show eval []=1 from rfl,mul_one]
  group

private theorem tailY_len (n k : ℤ) (s : List Segment) :
    (tailY n (k,s)).2.length=s.length := by
  induction s using List.reverseRecOn with
  | nil => rfl
  | append_singleton s b ih => rw [tailY_snoc]; simp

theorem wrap_exact (p : Stack) (h : inner p.2=true) :
    match wrap p with
    | .done a q => Sound p a q ∧ Done q
    | .again a q => Sound p a q ∧ inner q.2=true ∧ q.2.length+2=p.2.length := by
  rcases p with ⟨n,s⟩
  cases s with
  | nil =>
    rw [wrap_empty]
    refine ⟨?_,rfl,by simp⟩
    unfold Sound
    simp [pure]
  | cons a t =>
    induction t using List.reverseRecOn with
    | nil =>
      rw [wrap_single]
      exact ⟨honest_single n a,cyclic_single _,fun _ => rfl⟩
    | append_singleton s b ih =>
      rw [wrap_snoc]
      change inner (a::(s++[b]))=true at h
      by_cases hb : allowed (addGap n b) a=true
      · simp only [hb,↓reduceIte]
        refine ⟨honest_snoc n a b s,?_,fun _ => rfl⟩
        change cyclicOK ((a::s)++[addGap n b])=true
        rw [cyclic_snoc]
        rw [inner_append_gap]
        exact Bool.and_eq_true_iff.mpr ⟨h,hb⟩
      · have hz : allowed (addGap n b) a=false := by cases ha : allowed (addGap n b) a <;> simp_all
        simp only [hz,Bool.false_eq_true,↓reduceIte]
        refine ⟨honest_pinch n a b s hz, tailY_inner _ _ ?_, ?_⟩
        · have ht := inner_tail a (s++[b]) h
          exact inner_prefix s [b] ht
        · rw [tailY_len]
          simp only [List.length_cons, List.length_append, List.length_nil]
 

open Lean in
run_cmd do
  for d in [``wrap_exact] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"

end AK3.Terminal.Normalize
