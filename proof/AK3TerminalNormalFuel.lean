import AK3TerminalNormalWrap

namespace AK3.Terminal.Normalize
open AK3.Class31Orbit (fQuot fPi)

abbrev Normal := List Stack × Stack

def anchorEval (c : List Stack) : fQuot := (c.map interp).prod

def cyclicFuel : ℕ → Stack → Normal
  | 0,p => ([],p)
  | f+1,p =>
    match wrap p with
    | .done a q => ([a],q)
    | .again a q =>
      let r := cyclicFuel f q
      (a::r.1,r.2)

def normalize (w : List Letter) : Normal :=
  let p := interior w
  cyclicFuel p.2.length p

theorem fuel_exact (f : ℕ) (p : Stack)
    (hInner : inner p.2=true) (hFuel : p.2.length≤f) :
    let r := cyclicFuel f p
    interp p=anchorEval r.1*interp r.2*(anchorEval r.1)⁻¹ ∧ Done r.2 := by
  induction f generalizing p with
  | zero =>
    have hNil : p.2=[] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hFuel)
    change interp p=anchorEval []*interp p*(anchorEval [])⁻¹ ∧ Done p
    refine ⟨by simp [anchorEval],?_,?_⟩
    · rw [hNil]; rfl
    · intro h; exact (h hNil).elim
  | succ f ih =>
    have w := wrap_exact p hInner
    cases hw : wrap p with
    | done a q =>
      rw [hw] at w
      simp only [cyclicFuel,hw,anchorEval,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
      exact w
    | again a q =>
      rw [hw] at w
      have hb : q.2.length≤f := by
        have hl := w.2.2
        omega
      obtain ⟨hc,hd⟩ := ih q w.2.1 hb
      simp only [cyclicFuel,hw,anchorEval,List.map_cons,List.prod_cons]
      refine ⟨?_,hd⟩
      calc
        interp p = interp a*interp q*(interp a)⁻¹ := w.1
        _ = _ := by
          rw [hc]
          unfold anchorEval
          group

theorem normalize_exact (w : List Letter) :
    let r := normalize w
    fPi (FreeGroup.mk w)=anchorEval r.1*interp r.2*(anchorEval r.1)⁻¹ ∧ Done r.2 := by
  have ⟨ev,hn⟩ := interior_exact w
  have h := fuel_exact (interior w).2.length (interior w) hn (Nat.le_refl _)
  simpa only [normalize,ev] using h

private def x : Letter := (0,true)
private def X : Letter := (0,false)
private def y : Letter := (1,true)
private def Y : Letter := (1,false)

/- Controls cover both signed interior pinches, a negative nondivisible
   interior seam that remains legal, and a two-pinch cyclic-only loop
   ending with a *nontrivial* zero-stable-letter remainder. -/
theorem interior_controls :
    interior [x,y,y,y,y,X]=(3,[]) ∧
    interior [X,Y,Y,Y,x]=(-4,[]) ∧
    interior [X,Y,x]=(0,[(false,-1),(true,0)]) := by decide +kernel

theorem wrap_controls :
    normalize [x,x,y,X,X]=([(0,[(true,0)]),(0,[(true,1)]),(0,[])],(1,[])) ∧
    (normalize [X,Y,x,y]).2=(0,[(false,-1),(true,1)]) ∧
    (normalize [x,x,Y,Y,Y,Y,Y,X]).2=(0,[(true,-5)]) := by decide +kernel

open Lean in
run_cmd do
  for d in [``fuel_exact,``normalize_exact,``interior_controls,``wrap_controls] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"

end AK3.Terminal.Normalize
