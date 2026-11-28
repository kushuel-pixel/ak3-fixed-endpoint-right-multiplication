import AK3SSevenWords

namespace AK3.SSeven
open Verify.AtomicSemantics

abbrev Syll := Fin 2 × Nat
abbrev Tape := List Syll
abbrev Sheet := Fin 7

def ySyll (i : Sheet) : Syll :=
  if i=0 then (0,1) else if i=1 ∨ i=2 ∨ i=4 then (1,2) else (0,3)

def inverseSyll (a : Syll) : Syll := (a.1,5-(a.2%5))
def inverseTape (a : Tape) : Tape := a.reverse.map inverseSyll

/-- Projected Schreier correction at the positive y transition.
Crossing x carries a trivial weight since x^7 is killed. -/
def letterStep (i : Sheet) (a : Letter) : Sheet×Tape :=
  if a.1=0 then (if a.2 then i+1 else i-1,[])
  else if a.2 then (4*i,[ySyll i])
  else (2*i,[inverseSyll (ySyll (2*i))])

def normStep (a : Syll) (w : Tape) : Tape :=
  let k := a.2%5
  match w with
  | [] => if k=0 then [] else [(a.1,k)]
  | b::bs =>
    if a.1=b.1 then
      let l := (k+b.2)%5
      if l=0 then bs else (a.1,l)::bs
    else if k=0 then b::bs else (a.1,k)::b::bs

def normal (w : Tape) : Tape := w.foldr normStep []

def read (w : Word) (i : Sheet) : Sheet×Tape :=
  match w with
  | [] => (i,[])
  | a::w =>
    let (j,t) := letterStep i a
    let (k,r) := read w j
    (k,t.foldr normStep r)

def yshift (k : Nat) (w : Tape) : Tape := (0,5-(k%5))::w++[(0,k)]
def pTape : Tape := [(0,3),(1,2),(0,4),(1,3),(0,2),(1,4),(0,2),
  (1,1),(0,2),(1,4),(0,4),(1,4),(0,1)]
def hTape : Tape := [(0,1),(1,4),(0,3)]
def r6Product : Tape := pTape ++ yshift 3 hTape ++ yshift 4 (inverseTape pTape) ++ yshift 1 pTape

def sylEval {G : Type} [Group G] (y u : G) (s : Syll) : G :=
  (if s.1=0 then y else u)^s.2

def evaluate {G : Type} [Group G] (y u : G) : Tape→G
  | [] => 1
  | a::w => sylEval y u a * evaluate y u w

theorem evaluate_append {G : Type} [Group G] (y u : G) (a b : Tape) :
    evaluate y u (a++b) = evaluate y u a * evaluate y u b := by
  induction a with
  | nil => simp [evaluate]
  | cons t a ih => simp only [List.cons_append,evaluate,ih,mul_assoc]

theorem fifth_mod {G : Type} [Group G] (g : G) (H : g^5=1) (n : Nat) :
    g^(n%5)=g^n := by
  calc
    g^(n%5) = g^(n%5) * (g^5)^(n/5) := by rw [H,one_pow,mul_one]
    _ = g^(n%5 + 5*(n/5)) := by rw [pow_add,pow_mul]
    _ = g^n := by rw [Nat.mod_add_div]

theorem scalar_five {G : Type} [Group G] (y u : G) (Y : y^5=1) (U : u^5=1) (a : Fin 2) :
    (if a=0 then y else u)^5=1 := by
  split <;> assumption

theorem normStep_sound {G : Type} [Group G] (y u : G) (Y : y^5=1) (U : u^5=1) (a : Syll) (w : Tape) :
    evaluate y u (normStep a w)=sylEval y u a * evaluate y u w := by
  let g := if a.1=0 then y else u
  have Base : g^5=1 := scalar_five y u Y U a.1
  have k := fifth_mod g Base a.2
  cases w with
  | nil =>
    unfold normStep
    dsimp only
    by_cases Z : a.2%5=0
    · simp only [Z,ite_true,evaluate,sylEval,mul_one]
      simpa [Z,g] using k
    · simp only [Z,ite_false,evaluate,sylEval,mul_one]
      exact k
  | cons b bs =>
    unfold normStep
    dsimp only
    by_cases S : a.1=b.1
    · have tot : g^((a.2%5+b.2)%5)=g^a.2 * g^b.2 := by
        rw [fifth_mod g Base (a.2%5+b.2),pow_add,k]
      simp only [S,ite_true]
      by_cases Z : (a.2%5+b.2)%5=0
      · rw [Z] at tot
        simp only [Z,ite_true,evaluate,sylEval,←S,←mul_assoc]
        have h : 1=g^a.2*g^b.2 := by simpa only [pow_zero] using tot
        rw [←h,one_mul]
      · simp only [Z,ite_false,evaluate,sylEval,←S,←mul_assoc]
        exact congrArg (fun z=>z*evaluate y u bs) tot
    · simp only [S,ite_false]
      by_cases Z : a.2%5=0
      · rw [Z,pow_zero] at k
        simp only [Z,ite_true,evaluate,sylEval]
        rw [←k,one_mul]
      · simp only [Z,ite_false,evaluate,sylEval]
        exact congrArg (fun z=>z*((if b.1=0 then y else u)^b.2 * evaluate y u bs)) k

theorem normFold_sound {G : Type} [Group G] (y u : G) (Y : y^5=1) (U : u^5=1) (a b : Tape) :
    evaluate y u (a.foldr normStep b)=evaluate y u a * evaluate y u b := by
  induction a with
  | nil => simp [evaluate]
  | cons v w ih => simp only [List.foldr_cons,normStep_sound y u Y U,ih,evaluate,mul_assoc]

theorem normal_sound {G : Type} [Group G] (y u : G) (Y : y^5=1) (U : u^5=1) (a : Tape) :
    evaluate y u (normal a)=evaluate y u a := by
  simpa only [normal,evaluate,mul_one] using normFold_sound y u Y U a []

open Lean in
run_cmd do
  for n in [``fifth_mod,``normStep_sound,``normFold_sound,``normal_sound] do
    unless (← Lean.collectAxioms n).all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {n}"
end AK3.SSeven
