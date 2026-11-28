import AnchoredMate

namespace AK3.SSeven.FreeCap.Anchored
open Equiv SewnCount Vertex Scaffold CoeffErasure

def rowWord {ds : List Cell} (f : FaceId ds) : Word :=
  letters ((Blocks ds)[f.val])

def exceptionRow (ds : List Cell) : FaceId ds :=
  ⟨ds.length,by change ds.length<(inner 0 ds).length; rw [inner_count]; omega⟩

theorem row_word {ds : List Cell} (f : FaceId ds) :
    rowWord f = if h : f.val<ds.length then FreeGroup.invRev (signed ds[f.val]) else [c] := by
  have hmap : f.val < ((inner 0 ds).map letters).length := by simp
  have hrhs : f.val < (ds.map (fun d => FreeGroup.invRev (signed d)) ++ [[c]]).length :=
    (inner_letters 0 ds) ▸ hmap
  have e := congrArg (fun L : List Word => L[f.val]?) (inner_letters 0 ds)
  rw [List.getElem?_eq_getElem hmap, List.getElem?_eq_getElem hrhs] at e
  simp only [List.getElem_map,Option.some.injEq] at e
  change rowWord f = _ at e
  rw [e]
  split <;> rename_i h
  · rw [List.getElem_append_left (by simpa using h),List.getElem_map]
  · rw [List.getElem_append_right (by simpa using h)]
    simp

theorem exception_read_inner (ds : List Cell) : rowWord (exceptionRow ds)=[c] := by
  rw [row_word]
  simp [exceptionRow]

theorem slot_read {ds : List Cell} (f : FaceId ds) (i : Slot f) :
    read ⟨f,i⟩ = (rowWord f)[i.val]'(by simp [rowWord,letters]) := by
  simp [rowWord,letters,read,fromPlace]

theorem proper_row_has_stable (d : Cell) (j : Sheet) (hd : d.kind=some j) :
    ∃ a ∈ FreeGroup.invRev (signed d), (a : Letter).1=1 := by
  cases e : d.sign
  · suffices h : ∃ a ∈ face (some j), (a : Letter).1=1 by
      simpa [signed,e,hd,FreeGroup.invRev_invRev] using h
    fin_cases j <;> exact ⟨t,by decide +kernel,rfl⟩
  · suffices h : ∃ a ∈ FreeGroup.invRev (face (some j)), (a : Letter).1=1 by
      simpa [signed,e,hd] using h
    fin_cases j <;> exact ⟨t,by decide +kernel,rfl⟩

/-- If an original nonexceptional face has no retained side, it is a
coefficient-relator face, with total literal coefficient zero mod 5. -/
theorem unhit_row_zero {ds : List Cell} (f : FaceId ds)
    (hn : f ≠ exceptionRow ds) (no : ∀ i : Slot f, ¬ stable ⟨f,i⟩) :
    wordResidue (rowWord f)=0 := by
  have hlen : f.val < ds.length+1 := calc
    _ < (inner 0 ds).length := f.isLt
    _ = _ := inner_count 0 ds
  have hlt : f.val<ds.length := by
    by_contra! hh
    apply hn
    exact Fin.ext (by change f.val=ds.length; omega)
  rw [row_word,dite_eq_left hlt]
  cases eq : ds[f.val].kind with
  | none => exact five_face_zero _ eq
  | some j =>
    obtain ⟨l,hm,hs⟩ := proper_row_has_stable ds[f.val] j eq
    have belongs : l ∈ rowWord f := by simpa only [row_word,dite_eq_left hlt] using hm
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp belongs
    let k : Slot f := ⟨i,by simpa [rowWord,letters] using hi⟩
    exact False.elim ((no k) (by unfold stable; rw [slot_read]; exact he ▸ hs))

#print axioms exception_read_inner
#print axioms unhit_row_zero
end AK3.SSeven.FreeCap.Anchored
