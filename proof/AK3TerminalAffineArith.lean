import AK3TerminalLift

namespace AK3.Terminal.Affine
open AK3.Class31Orbit (fQuot fx fy)
open AK3.RestartExit (xY)
noncomputable section

def D (m : ℕ) : ℤ := 4^m-3^m

def sum : List ℤ → ℤ
  | [] => 0
  | a::as => 4^as.length*a+3*sum as

def word : List ℤ → fQuot
  | [] => 1
  | a::as => xY a * word as

theorem D_succ (m : ℕ) : D (m+1)=4*D m+3^m := by
  unfold D
  rw [pow_succ,pow_succ]
  ring

theorem D_nonneg (m : ℕ) : 0≤D m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [D_succ]
    have p : 0≤(3:ℤ)^m := pow_nonneg (by decide) _
    omega

theorem D_pos {m : ℕ} (hm : 0<m) : 0<D m := by
  cases m with
  | zero => omega
  | succ m =>
    rw [D_succ]
    have h := D_nonneg m
    have p : 0<(3:ℤ)^m := pow_pos (by decide) _
    omega

theorem D_mod3 {m : ℕ} (hm : 0<m) : D m%3=1 := by
  have h4 (n : ℕ) : ((4:ℤ)^n)%3=1 := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [pow_succ,Int.mul_emod,ih]
      decide
  have h3 : ((3:ℤ)^m)%3=0 := by
    cases m with
    | zero => omega
    | succ n => rw [pow_succ,Int.mul_emod]; simp
  unfold D
  rw [Int.sub_emod,h4,h3]
  decide

theorem sum_append_singleton (w : List ℤ) (a : ℤ) :
    sum (w++[a])=4*sum w+3^w.length*a := by
  induction w with
  | nil => simp [sum]
  | cons b w ih =>
    simp only [List.cons_append,sum,List.length_append,List.length_nil,List.length_cons,ih,pow_succ]
    ring

theorem rotation (w : List ℤ) (a : ℤ) :
    4*sum (a::w)-3*sum (w++[a])=D (a::w).length*a := by
  rw [sum_append_singleton]
  simp only [sum,D,List.length_cons,pow_succ]
  ring

theorem cancel_three {m : ℕ} (hm : 0<m) (v : ℤ) (h : D m∣3*v) : D m∣v := by
  obtain ⟨u,hu⟩ := h
  have one : 1=D m-3*(D m/3) := by have h := D_mod3 hm; omega
  refine ⟨v-(D m/3)*u,?_⟩
  calc
    v = (D m-3*(D m/3))*v := by rw [←one,one_mul]
    _ = D m*v-(D m/3)*(3*v) := by ring
    _ = _ := by rw [hu]; ring

theorem splice (t u : ℤ) : xY (4*t-3*u)=fy^(3*t)*fx*fy^(-3*u) := by
  have e : fx⁻¹*fy^(3*t)*fx=fy^(4*t) := AK3.RestartFreeY.pinch t
  have eq : fy^(3*t)*fx=fx*fy^(4*t) := by
    calc
      _ = fx*(fx⁻¹*fy^(3*t)*fx) := by group
      _ = _ := by rw [e]
  rw [eq,mul_assoc,←zpow_add]
  unfold xY
  congr 2
  omega

private theorem telescope_aux (m : ℕ) (hm : 0<m) (todo done : List ℤ)
    (hLen : todo.length+done.length=m) (t : ℤ) (hStart : sum (todo++done)=D m*t) :
    ∃ u : ℤ, sum (done++todo)=D m*u ∧
      word todo=fy^(3*t)*fx^todo.length*fy^(-3*u) := by
  induction todo generalizing done t with
  | nil =>
    refine ⟨t,by simpa using hStart,?_⟩
    simp only [word,List.length_nil,pow_zero,mul_one]
    rw [←zpow_add,show 3*t+ -3*t=0 by ring,zpow_zero]
  | cons a w ih =>
    have hD : D (a::(w++done)).length=D m := by
      have e : (a::(w++done)).length=m := by simp at hLen ⊢; omega
      rw [e]
    have rot := rotation (w++done) a
    rw [hD] at rot
    change sum (a::(w++done))=D m*t at hStart
    rw [hStart, List.append_assoc] at rot
    have hDiv : D m∣3*sum (w++(done++[a])) := by
      refine ⟨4*t-a,?_⟩
      rw [show D m*(4*t-a)=4*(D m*t)-D m*a by ring]; omega
    obtain ⟨v,hv⟩ := cancel_three hm _ hDiv
    have hA : a=4*t-3*v := by
      rw [hv] at rot
      have e : D m*(a-(4*t-3*v))=0 := by
        rw [show D m*(a-(4*t-3*v))=D m*a-4*(D m*t)+3*(D m*v) by ring]; omega
      have q := (mul_eq_zero.mp e).resolve_left (ne_of_gt (D_pos hm))
      omega
    have hLen' : w.length+(done++[a]).length=m := by simp at hLen ⊢; omega
    obtain ⟨u,hu,wordTail⟩ := ih (done++[a]) hLen' v hv
    refine ⟨u,by simpa only [List.append_assoc,List.singleton_append] using hu,?_⟩
    change xY a*word w=fy^(3*t)*fx^(w.length+1)*fy^(-3*u)
    conv_lhs => rw [hA,splice,wordTail]
    rw [pow_succ']
    have e : fy^(-3*v)*fy^(3*v)=1 := by rw [←zpow_add,show -3*v+3*v=0 by ring,zpow_zero]
    calc
      _ = fy^(3*t)*fx*(fy^(-3*v)*fy^(3*v))*fx^w.length*fy^(-3*u) := by group
      _ = _ := by rw [e,mul_one]; group

/-- The arithmetic gate gives an actual conjugator, not just an image. -/
theorem explicit_conjugator (w : List ℤ) (hm : 0<w.length) (h : D w.length∣sum w) :
    ∃ t : ℤ, sum w=D w.length*t ∧ word w=fy^(3*t)*fx^w.length*(fy^(3*t))⁻¹ := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨u,hu,e⟩ := telescope_aux w.length hm w [] (by simp) t (by simpa using ht)
  have htu : t=u := by
    simp only [List.nil_append] at hu
    exact mul_left_cancel₀ (ne_of_gt (D_pos hm)) (ht.symm.trans hu)
  refine ⟨t,ht,?_⟩
  rw [←htu,show -3*t=-(3*t) by ring,zpow_neg] at e
  exact e

end
open Lean in
run_cmd do
  for d in [``D_pos,``D_mod3,``rotation,``cancel_three,``splice,``explicit_conjugator] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"

end AK3.Terminal.Affine
