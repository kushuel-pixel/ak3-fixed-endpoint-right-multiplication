import AK3TerminalPhysicalInventory

namespace AK3.Terminal.Frontier
open AK3.RawCN (NOnly COnly)
open AK3.Terminal.Normalize (terminalB terminalB_exact literal_failure)
open AK3.Class31Route (E3)
open AK3.RestartExit (D3 project xY)
open Verify.AtomicSemantics (Move wordRun evalState WordState moveId)

def prepIDs : List Move := [.m0,.m1,.m2,.m3,.m4,.m5]
def onePrep : List (List Move) := prepIDs.map (fun i=>[i])
def twoPrep : List (List Move) := prepIDs.flatMap (fun i=>prepIDs.map (fun j=>[i,j]))

theorem in_prepIDs (m : Move) (hm : moveId m<6) : m∈prepIDs := by
  cases m <;> simp_all [prepIDs,moveId]

theorem prep_cover (ms : List Move) (hn : NOnly ms) (hl : ms.length≤2) :
    ms=[] ∨ ms∈onePrep ∨ ms∈twoPrep := by
  cases ms with
  | nil => exact Or.inl rfl
  | cons a t =>
    have ha := in_prepIDs a (hn a (List.mem_cons_self ..))
    cases t with
    | nil => exact Or.inr (Or.inl (List.mem_map.mpr ⟨a,ha,rfl⟩))
    | cons b t =>
      have hb := in_prepIDs b (hn b (by simp))
      have hnil : t=[] := by
        apply List.length_eq_zero_iff.mp
        simp only [List.length_cons] at hl
        omega
      subst t
      exact Or.inr (Or.inr (List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩))

theorem prep_counts :
    prepIDs.length=6 ∧ onePrep.length=6 ∧ twoPrep.length=36 ∧
      onePrep.Nodup ∧ twoPrep.Nodup := by decide +kernel

def rejectAfter (p : WordState) (ps : List (List Move)) : Bool :=
  ps.all (fun ns => !(terminalB (wordRun ns p)))

def rejectOne (i : ℕ) : Bool := rejectAfter (rawCut i) onePrep
def rejectTwo (i : ℕ) : Bool := rejectAfter (rawCut i) twoPrep

theorem reject_member {p : WordState} {ps : List (List Move)} {ns : List Move}
    (h : rejectAfter p ps=true) (m : ns∈ps) :
    terminalB (wordRun ns p)=false := by
  have q := List.all_eq_true.mp h ns m
  simpa using q

private theorem word_append (a b : List Move) (p : WordState) :
    wordRun (a++b) p=wordRun b (wordRun a p) := by
  induction a generalizing p with
  | nil => rfl
  | cons m a ih => exact ih _

theorem prep_reject_literal (p : WordState) (pre cs ns : List Move)
    (h : terminalB (wordRun pre p)=false) (hc : COnly cs) (hn : NOnly ns) :
    wordRun (pre++(cs++ns)) p≠E3 ∧ wordRun (pre++(cs++ns)) p≠D3 := by
  rw [word_append]
  exact literal_failure _ h cs ns hc hn

theorem prep_reject_projected (p : WordState) (pre : List Move) (k : ℤ)
    (h : terminalB (wordRun pre p)=false) :
    ¬ ∃ cs ns : List Move, COnly cs ∧ NOnly ns ∧
      project (evalState (wordRun (pre++(cs++ns)) p))=(1,xY k) := by
  rintro ⟨cs,ns,hc,hn,hh⟩
  rw [word_append] at hh
  have e := (terminalB_exact _ k).2 ⟨cs,ns,hc,hn,hh⟩
  rw [h] at e
  contradiction

open Lean in
run_cmd do
  for d in [``prep_cover,``prep_counts,``reject_member,``prep_reject_literal,``prep_reject_projected] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"

end AK3.Terminal.Frontier
