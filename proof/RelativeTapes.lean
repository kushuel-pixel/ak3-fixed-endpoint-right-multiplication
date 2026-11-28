import RelativeProducts

namespace AK3.SSeven.Relative
open Monoid.Coprod
noncomputable section

inductive RawLetter where
  | Y (e : ZMod 5)
  | V (e : ZMod 5)
  | T (pos : Bool)
  deriving DecidableEq

def rawEval : RawLetter → Ambient
  | .Y e => coeffIn (inl (Multiplicative.ofAdd e))
  | .V e => coeffIn (inr (Multiplicative.ofAdd e))
  | .T true => tA
  | .T false => tA⁻¹

def rawWord (w : List RawLetter) : Ambient := (w.map rawEval).prod

theorem rawWord_append (a b : List RawLetter) :
    rawWord (a++b)=rawWord a * rawWord b := by simp [rawWord]

def stableTape : ℤ → List RawLetter
  | .ofNat k => List.replicate k (.T true)
  | .negSucc k => List.replicate (k+1) (.T false)

theorem stableGen_power (k : ℤ) : stableGen^k=Multiplicative.ofAdd k := by
  apply Multiplicative.toAdd.injective
  change k • (1:Int)=k
  simp

theorem stableTape_value (k : ℤ) : rawWord (stableTape k) = stableIn (Multiplicative.ofAdd k) := by
  rw [←stableGen_power, map_zpow]
  cases k <;> simp [rawWord,rawEval,stableTape,tA,zpow_negSucc,inv_pow]

/-- Every relative ambient element has a finite tape with unit stable
letters, and with coefficients explicitly represented modulo five. -/
theorem literal_ambient (g : Ambient) : ∃ w : List RawLetter, rawWord w=g := by
  change ∃ w : List RawLetter, rawWord w=(show Monoid.Coprod Coeff Stable from g)
  induction (show Monoid.Coprod Coeff Stable from g) using Monoid.Coprod.induction_on with
  | inl a =>
    have eq : ∃ w : List RawLetter, rawWord w=coeffIn a := by
      induction a using Monoid.Coprod.induction_on with
      | inl i => exact ⟨[.Y i.toAdd],by simp [rawWord,rawEval]⟩
      | inr i => exact ⟨[.V i.toAdd],by simp [rawWord,rawEval]⟩
      | mul a b ia ib =>
        obtain ⟨u,eu⟩ := ia
        obtain ⟨v,ev⟩ := ib
        exact ⟨u++v,by rw [rawWord_append,eu,ev,map_mul]⟩
    exact eq
  | inr a => exact ⟨stableTape a.toAdd,stableTape_value a.toAdd⟩
  | mul a b ia ib =>
    obtain ⟨u,eu⟩ := ia
    obtain ⟨v,ev⟩ := ib
    exact ⟨u++v,by rw [rawWord_append,eu,ev]; rfl⟩

theorem torsionGen_power (k : Nat) : torsionGen^k=Multiplicative.ofAdd (k:ZMod 5) := by
  apply Multiplicative.toAdd.injective
  change k • (1:ZMod 5) = k
  simp

theorem conj_power (g a : Ambient) (k : Nat) :
    (g*a*g⁻¹)^k=g*a^k*g⁻¹ := by
  induction k with
  | zero => group
  | succ n ih => rw [pow_succ,ih,pow_succ]; group

def syllableTape (s : Syll) : List RawLetter :=
  if s.1=0 then [.Y (s.2:ZMod 5)] else [.T true,.V (s.2:ZMod 5),.T false]

def relativeFaceTape (i : Sheet) : List RawLetter := (relator i).flatMap syllableTape

theorem eval_syllable_tape (s : Syll) :
    rawWord (syllableTape s)=sylEval yA uA s := by
  unfold syllableTape sylEval
  split
  · simp [rawWord,rawEval,yA,coeffY,←map_pow,torsionGen_power]
  · rw [uA,conj_power]
    simp [rawWord,rawEval,vA,coeffV,←map_pow,torsionGen_power,mul_assoc]

theorem relativeFaceTape_eval (i : Sheet) : rawWord (relativeFaceTape i)=rel i := by
  have x (w : Tape) : rawWord (w.flatMap syllableTape)=evaluate yA uA w := by
    induction w with
    | nil => rfl
    | cons a w ih =>
      change rawWord (syllableTape a ++ w.flatMap syllableTape) =
        sylEval yA uA a * evaluate yA uA w
      rw [rawWord_append,eval_syllable_tape,ih]
  exact x (relator i)

structure TapeCell where
  sheet : Sheet
  positive : Bool
  stem : List RawLetter

def TapeCell.toBased (c : TapeCell) : BasedCell := ⟨c.sheet,c.positive,rawWord c.stem⟩
def readTapeCells (cs : List TapeCell) : Ambient := readCells (cs.map TapeCell.toBased)

theorem lift_cell_tapes (cs : List BasedCell) :
    ∃ tapes : List TapeCell, tapes.map TapeCell.toBased=cs := by
  induction cs with
  | nil => exact ⟨[],rfl⟩
  | cons c cs ih =>
    obtain ⟨tail,eq⟩ := ih
    obtain ⟨w,h⟩ := literal_ambient c.stem
    refine ⟨⟨c.sheet,c.positive,w⟩::tail,?_⟩
    cases c
    simp [TapeCell.toBased,eq] at *
    rw [h]

theorem collapse_literal_tapes (h : yQ=1) :
    ∃ ws : List TapeCell, ws≠[] ∧ readTapeCells ws=yA := by
  obtain ⟨cs,ne,eq⟩ := collapse_has_nonempty_cells h
  obtain ⟨ws,relate⟩ := lift_cell_tapes cs
  refine ⟨ws,fun z => ne (relate.symm.trans (by simp [z])),?_⟩
  simpa [readTapeCells,relate] using eq

#print axioms literal_ambient
#print axioms relativeFaceTape_eval
#print axioms collapse_literal_tapes
end
end AK3.SSeven.Relative
