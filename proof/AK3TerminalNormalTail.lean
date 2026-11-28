import AK3TerminalNormalInterior

namespace AK3.Terminal.Normalize
open AK3.Class31Orbit (fQuot fy)
open AK3.WeightedExit.BrittonSpelling (Segment eval allowed cyclicOK)

def addGap (n : ℤ) (b : Segment) : Segment := (b.1,b.2+n)

private def lastY (n : ℤ) : List Segment → List Segment
  | [] => []
  | [b] => [addGap n b]
  | a::b::s => a::lastY n (b::s)

def tailY (n : ℤ) : Stack → Stack
  | (k,[]) => (k+n,[])
  | (k,a::s) => (k,lastY n (a::s))

theorem eval_append (s t : List Segment) : eval (s++t)=eval s*eval t := by
  simp [eval,List.prod_append]

theorem eval_addGap (n : ℤ) (b : Segment) :
    eval [addGap n b]=eval [b]*fy^n := by
  simp only [eval_cons,addGap,show eval []=1 from rfl,mul_one,zpow_add,mul_assoc]

theorem tailY_empty (n k : ℤ) : tailY n (k,[])=(k+n,[]) := rfl

theorem tailY_snoc (n k : ℤ) (s : List Segment) (b : Segment) :
    tailY n (k,s++[b])=(k,s++[addGap n b]) := by
  have aux (t : List Segment) : lastY n (t++[b])=t++[addGap n b] := by
    induction t with
    | nil => rfl
    | cons a t ih =>
      cases t with
      | nil => rfl
      | cons j t =>
        change a::lastY n ((j::t)++[b]) = a::((j::t)++[addGap n b])
        rw [ih]
  cases s with
  | nil => rfl
  | cons a s => exact congrArg (fun t => (k,t)) (aux (a::s))

theorem tailY_eval (n : ℤ) (p : Stack) : interp (tailY n p)=interp p*fy^n := by
  rcases p with ⟨k,t⟩
  induction t using List.reverseRecOn with
  | nil => simp [tailY_empty,interp,zpow_add,show eval []=1 from rfl]
  | append_singleton s b ih =>
    rw [tailY_snoc]
    simp only [interp,eval_append,eval_addGap,mul_assoc]

theorem inner_append_gap (s : List Segment) (b : Segment) (n : ℤ) :
    inner (s++[addGap n b])=inner (s++[b]) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    cases s with
    | nil => cases a; rfl
    | cons d s =>
      change (allowed a d && inner ((d::s)++[addGap n b]))=(allowed a d && inner ((d::s)++[b]))
      rw [ih]

theorem inner_prefix (s t : List Segment) (h : inner (s++t)=true) :
    inner s=true := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    cases s with
    | nil => rfl
    | cons b s =>
      change (allowed a b && inner (b::(s++t)))=true at h
      have hh := Bool.and_eq_true_iff.mp h
      exact Bool.and_eq_true_iff.mpr ⟨hh.1,ih hh.2⟩

theorem tailY_inner (n : ℤ) (p : Stack) (h : inner p.2=true) :
    inner (tailY n p).2=true := by
  rcases p with ⟨k,t⟩
  induction t using List.reverseRecOn with
  | nil => rfl
  | append_singleton s b ih =>
    rw [tailY_snoc]
    exact (inner_append_gap s b n).trans h

private def zipped : List Segment → List Segment → Bool :=
  fun s t => (s.zip t).all (fun a => allowed a.1 a.2)

private theorem zipped_close (a b : Segment) (s : List Segment) :
    zipped (a::s) (s++[b]) = (inner (a::s) && allowed ((a::s).getLast (by simp)) b) := by
  induction s generalizing a with
  | nil => simp [zipped,inner]
  | cons q s ih =>
    change (allowed a q && zipped (q::s) (s++[b]))=_
    rw [ih]
    simp [inner,Bool.and_assoc]

theorem cyclic_snoc (a b : Segment) (s : List Segment) :
    cyclicOK (a::s++[b])=(inner (a::s++[b]) && allowed b a) := by
  change zipped (a::(s++[b])) ((s++[b])++[a])=_
  rw [zipped_close]
  simp

theorem cyclic_single (a : Segment) : cyclicOK [a]=true := by
  simp [cyclicOK,allowed]

open Lean in
run_cmd do
  for d in [``tailY_eval,``tailY_inner,``inner_prefix,``cyclic_snoc,``cyclic_single] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"

end AK3.Terminal.Normalize
