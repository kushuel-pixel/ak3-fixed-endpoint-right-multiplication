import AK3YCycleBoundary

namespace AK3.YBoundary
open AK3.Class31Orbit (fQuot fx fy)
open AK3.WeightedExit.BrittonSpelling (Segment allowed eval factor cyclicOK)
noncomputable section

/-- Nonempty stable-letter spelling with internal gaps only. Initial and
final exponents are supplied separately, so splicing never loses a gap. -/
inductive Run : Bool → Bool → Type
  | one (a : Bool) : Run a a
  | more {a b c : Bool} (gap : ℤ) (rest : Run b c) : Run a c

namespace Run
def stable (a : Bool) : fQuot := if a then fx else fx⁻¹

def core : Run a b → fQuot
  | .one a => stable a
  | .more (a:=a) g t => stable a*fy^g*core t

def size : Run a b → ℕ
  | .one _ => 1
  | .more _ t => 1+size t

def Good : Run a b → Prop
  | .one _ => True
  | .more (a:=a) (b:=b) g t => follows a g b ∧ Good t

def link : Run a b → ℤ → Run c d → Run a d
  | .one _,g,v => .more g v
  | .more k t,g,v => .more k (link t g v)

theorem core_link (u : Run a b) (g : ℤ) (v : Run c d) :
    core (link u g v)=core u*fy^g*core v := by
  induction u with
  | one => rfl
  | more k rest ih => simp only [link,core,ih]; group

theorem size_link (u : Run a b) (g : ℤ) (v : Run c d) :
    size (link u g v)=size u+size v := by
  induction u with
  | one => rfl
  | more k rest ih => simp only [link,size,ih,Nat.add_assoc]

theorem positive_size (u : Run a b) : 0<size u := by cases u <;> simp [size]

theorem good_link (u : Run a b) (g : ℤ) (v : Run c d)
    (hu : Good u) (hg : follows b g c) (hv : Good v) :
    Good (link u g v) := by
  induction u with
  | one => exact ⟨hg,hv⟩
  | more k t ih => exact ⟨hu.1,ih hu.2 hg⟩

theorem follows_reverse {a b : Bool} {k : ℤ} (h : follows a k b) :
    follows (!b) (-k) (!a) := by
  cases a <;> cases b <;> simp [follows,allowed] at h ⊢ <;> omega

def reverse : Run a b → Run (!b) (!a)
  | .one a => .one (!a)
  | .more (a:=a) g t => link (reverse t) (-g) (.one (!a))

theorem core_reverse (u : Run a b) : core (reverse u)=(core u)⁻¹ := by
  induction u with
  | one a => cases a <;> simp [reverse,core,stable]
  | more g t ih =>
    rw [reverse,core_link,ih,core,core,zpow_neg,mul_inv_rev,mul_inv_rev]
    have h (p : Bool) : stable (!p)=(stable p)⁻¹ := by cases p <;> simp [stable]
    rw [h,mul_assoc]

theorem good_reverse (u : Run a b) (h : Good u) : Good (reverse u) := by
  induction u with
  | one => trivial
  | more k t ih =>
    exact good_link _ _ _ (ih h.2) (follows_reverse h.1) trivial

theorem size_reverse (u : Run a b) : size (reverse u)=size u := by
  induction u with
  | one => rfl
  | more g t ih => rw [reverse,size_link,ih,size,size]; omega

def spell (l : ℤ) (u : Run a b) (r : ℤ) : fQuot := fy^l*core u*fy^r

theorem spell_reverse (l : ℤ) (u : Run a b) (r : ℤ) :
    spell (-r) (reverse u) (-l)=(spell l u r)⁻¹ := by
  rw [spell,spell,core_reverse,zpow_neg,zpow_neg,mul_inv_rev,mul_inv_rev]
  group

def pack : Run a b → ℤ → List Segment
  | .one a,k => [(a,k)]
  | .more (a:=a) g t,k => (a,g)::pack t k

theorem pack_eval (u : Run a b) (k : ℤ) : eval (pack u k)=core u*fy^k := by
  induction u with
  | one a => simp [pack,eval,factor,core,stable]
  | more g t ih =>
    change factor (_,g)*eval (pack t k)=_
    rw [ih,core]
    unfold factor stable
    group

theorem pack_size (u : Run a b) (k : ℤ) : (pack u k).length=size u := by
  induction u with
  | one => rfl
  | more g t ih => simp only [pack,size,List.length_cons,ih,Nat.add_comm]

theorem pack_head (u : Run a b) (k : ℤ) :
    ∃ g, (pack u k).head?=some (a,g) := by
  cases u <;> exact ⟨_,rfl⟩

theorem pack_chain (u : Run a b) (k : ℤ) (z : Segment) (hu : Good u)
    (hb : follows b k z.1) :
    (pack u k++[z]).IsChain (fun a b => allowed a b=true) := by
  induction u with
  | one a => exact List.isChain_pair.mpr hb
  | @more a c b g t ih =>
    obtain ⟨gg,hgg⟩ := pack_head t k
    have step : allowed (a,g) (c,gg)=true := hu.1
    have next := ih hu.2 hb
    rw [pack,List.cons_append]
    apply List.isChain_cons.mpr
    refine ⟨?_,next⟩
    intro q hq
    rw [List.head?_append,hgg] at hq
    have e : (c,gg)=q := by simpa using hq
    rwa [←e]

theorem packed_cycle (u : Run a b) (k : ℤ) (hu : Good u) (hb : follows b k a) :
    cyclicOK (pack u k)=true := by
  obtain ⟨g,hg⟩ := pack_head u k
  have h := pack_chain u k (a,g) hu hb
  cases hx : pack u k with
  | nil => simp [hx] at hg
  | cons a' s =>
    rw [hx,List.head?_cons,Option.some.injEq] at hg
    subst a'
    rw [hx] at h
    have chain := List.isChain_cons_append_singleton_iff_forall₂.mp h
    have bridge {l t : List Segment} (q : List.Forall₂ (fun a b => allowed a b=true) l t) :
        (l.zip t).all (fun v => allowed v.1 v.2)=true := by
      induction q with
      | nil => rfl
      | cons h _ ih => simp [h,ih]
    simpa [cyclicOK] using bridge chain
end Run

end
open Lean in
run_cmd do
  for d in [``Run.core_link,``Run.size_link,``Run.good_link,``Run.core_reverse,``Run.good_reverse,
    ``Run.size_reverse,``Run.spell_reverse,``Run.pack_eval,``Run.packed_cycle] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"

end AK3.YBoundary
